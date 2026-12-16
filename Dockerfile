FROM python:3.12-slim
WORKDIR /app
COPY requirements.txt .
RUN pip install --no-cache-dir -r requirements.txt
COPY servidor.py .
ENV PORT=7777 BANCO=/app/dados/contas.db
RUN mkdir -p /app/dados
EXPOSE 7777
CMD ["python", "servidor.py"]
