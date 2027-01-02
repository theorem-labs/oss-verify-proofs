(*         TRIAL 2026-10-30 (ZI_INFLATE_P converter route): J6S/Callee6i carried to the dsl plain image by        's pipeline
(* sizeof_args: 7160 -> 7176 (zl14-85kb) *)
   (tablify value mode against                      +                         ). Scratch only. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require AddrP.
(* tablify: table AddrEP.v md5 11db04b691a4262eab0cf7f64c3616fe *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InftreesCoverage.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require DPImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflRod6p InflCtx6p.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(* [comment removed for export] *)
Definition A6P_ITABLE : Z := AddrP.f_inflate_table.
(* [comment removed for export] *)
Definition ITFR6p : Z := 192.

(* [comment removed for export] *)
Definition cty6p (ty : codetype) : Z := match ty with CODES => 0 | LENS => 1 | DISTS => 2 end.

(* [comment removed for export] *)
Definition it_ret   (r : Z * arr * Z * Z * arr) : Z   := fst (fst (fst (fst r))).
Definition it_tbl   (r : Z * arr * Z * Z * arr) : arr := snd (fst (fst (fst r))).
Definition it_table (r : Z * arr * Z * Z * arr) : Z   := snd (fst (fst r)).
Definition it_bits  (r : Z * arr * Z * Z * arr) : Z   := snd (fst r).
Definition it_work  (r : Z * arr * Z * Z * arr) : arr := snd r.

(* [comment removed for export] *)
Definition it_clob6p : list reg := (1 :: c_clob)%bv.

Definition itable_run6p : Prop :=
  forall (M : word -> option byte) (R : bvmap 5 word) (ty : codetype)
         (S lo codes nx bits pb usp : Z) (ra : word) (lens tbl work : arr),
    (* [comment removed for export] *)
    getr R 10 = zw (cty6p ty) -> getr R 11 = zw (S + 168 + 2 * lo) -> getr R 12 = zw codes ->
    getr R 13 = zw (S + 160) -> getr R 14 = zw pb -> getr R 15 = zw (S + 808) ->
    getr R 2 = zw usp -> getr R 1 = ra -> ret_ok ra ->
    (pb = S + 136 \/ pb = S + 140) ->
    (* [comment removed for export] *)
    0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> offimg S 7176 ->
    IMG6P_TOP + ITFR6p <= usp -> usp < 2 ^ 63 -> usp <= 2 ^ 47 -> usp mod 16 = 0 -> S + 7176 <= usp - ITFR6p ->   (* [comment removed for export] *)
    (* [comment removed for export] *)
    mapped M (usp - ITFR6p) ITFR6p -> mapped M S 7176 -> rod6p_clear M ->
    arr_len lens = 320 -> arr_len tbl = 1444 -> arr_len work = 288 ->
    cells DPImg.psegs M (S + 168) 2 2 320 (arr_get lens) ->
    cells DPImg.psegs M (S + 1384) 4 4 1444 (arr_get tbl) ->
    cells DPImg.psegs M (S + 808) 2 2 288 (arr_get work) ->
    cell DPImg.psegs M (S + 160) 8 (S + 1384 + 4 * nx) -> cell DPImg.psegs M pb 4 bits ->
    (forall i, 0 <= i < 320 -> 0 <= arr_get lens i < 65536) ->
    (forall i, 0 <= i < 1444 -> 0 <= arr_get tbl i < 2 ^ 32) ->
    (forall i, 0 <= i < 288 -> 0 <= arr_get work i < 65536) ->
    (* [comment removed for export] *)
    0 <= lo -> lo + codes <= 320 -> 0 <= codes <= 288 ->
    (forall s, 0 <= s < codes -> arr_get lens (lo + s) <= 15) ->
    (ty = CODES -> codes <= 19 /\ bits = 7 /\ (forall s, 0 <= s < codes -> arr_get lens (lo + s) <= 7)) ->
    (ty = DISTS -> codes <= 32) ->
    (* s1 2026-11-12 (p12, lext back to 203): a LENS call has codes <= 286 (inflate's TABLE arm rejects nlen > 286);
       with it the walk reads lbase / lext only below entry 29, where the 1.4 image and the model agree *)
    (ty = LENS -> codes <= 286) ->
    1 <= bits <= 15 -> 0 <= nx -> nx + it_room ty <= 1444 ->
    let r := inflate_table ty lens lo codes tbl nx bits work in
    exists R' M',
      msteps DPImg.psegs (mkst R (zw A6P_ITABLE) M s6p_rom) (mkst R' ra M' s6p_rom)
      /\ getr R' 10 = zw (it_ret r) /\ (it_ret r = 0 \/ it_ret r = 1 \/ it_ret r = -1)
      /\ getr R' 2 = zw usp
      /\ (forall rg : reg, reg_in rg it_clob6p = false -> getr R' rg = getr R rg)   (* [comment removed for export] *)
      /\ cells DPImg.psegs M' (S + 168) 2 2 320 (arr_get lens)
      /\ cells DPImg.psegs M' (S + 1384) 4 4 1444 (arr_get (it_tbl r))
      /\ cells DPImg.psegs M' (S + 808) 2 2 288 (arr_get (it_work r))
      /\ cell DPImg.psegs M' (S + 160) 8 (S + 1384 + 4 * it_table r) /\ cell DPImg.psegs M' pb 4 (it_bits r)
      /\ arr_len (it_tbl r) = 1444 /\ arr_len (it_work r) = 288
      /\ (forall i, 0 <= i < 1444 -> 0 <= arr_get (it_tbl r) i < 2 ^ 32)
      /\ (forall i, 0 <= i < 288 -> 0 <= arr_get (it_work r) i < 65536)
      /\ (it_ret r = 0 -> 1 <= it_bits r <= 15 /\ nx + 2 <= it_table r <= nx + it_room ty)
      /\ (forall x : word, M x <> None -> M' x <> None)
      /\ (forall x : word,
            ~ (usp - ITFR6p <= bv_unsigned x < usp) -> ~ (S + 808 <= bv_unsigned x < S + 7160) ->
            ~ (S + 160 <= bv_unsigned x < S + 168) -> ~ (pb <= bv_unsigned x < pb + 4) ->
            M' x = M x).
End FXG.
