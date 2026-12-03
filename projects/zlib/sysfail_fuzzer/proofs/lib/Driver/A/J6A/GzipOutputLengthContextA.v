(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate GzipOutputLengthContextA to the zlib scripted driver library. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState Inftrees InflateArms
  Inflate InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require InflDec6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputCtxA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_LenS5a.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Definition dist_factsA (NI NO WN : Z) (s : inflate_state) (c : icall) : Prop :=
  is_sane s = 1 /\ 3 <= is_length s <= 258 /\ - 2 ^ 31 <= is_back s < 2 ^ 31
  /\ 0 <= is_whave s <= is_wsize s /\ 0 <= is_wnext s <= is_wsize s
  /\ arr_len (is_window s) = WN /\ (is_wsize s = 0 \/ is_wsize s = WN)
  /\ (forall i, 0 <= i < WN -> 0 <= arr_get (is_window s) i < 256)
  /\ CINV NI NO c
  /\ (exists ext, tab_ok DISTS (cat (is_codes s) (is_distcode s)) (is_distbits s) ext = true /\ ext <= cext (is_distcode s))
  /\ InflDec6.cofs_ok (is_distcode s).
Definition lenext_factsA (NI NO WN : Z) (s : inflate_state) (c : icall) : Prop :=
  3 <= is_length s /\ 0 <= is_extra s <= 15 /\ is_length s + Z.shiftl 1 (is_extra s) - 1 <= 258
  /\ dist_factsA NI NO WN s c.

Section W.
  Variable v : icvA.
  Local Abbreviation S := (ca_S v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

   
  Definition LXREGA (w : iw) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    LMEMAN v w M /\ LXA v w /\ LFIXA v R /\ LVARSA v w R /\ cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3)
    /\ getr R 5 = zw (S + 7164).
End W.

Section Stmts.
   
  Definition lenext_nzA : Prop :=
    forall (v : icvA) (RNG : footprint) (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word)
           (M : word -> option byte),
      ictxA v -> IAFP v RNG ->
      is_mode s = LENEXT -> lenext_factsA (ca_NI v) (ca_NO v) (ca_WN v) s c -> RINV (ca_NI v) (ca_NO v) r ->
      is_extra s <> 0 ->
      LXREGA v (mkW s c r) R M -> getr R 13 = zw (is_extra s) ->
      4 <= ir_next r ->    
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R (zw ials_X) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ arm_postA v (mkW s c r) M (arm_LENEXT ivar_16 (mkW s c r)) R' M' pc'
        /\ res_frameN v (mkW s c r) M (arm_LENEXT ivar_16 (mkW s c r)) M'.

   
  Definition lenext_ztailA : Prop :=
    forall (v : icvA) (RNG : footprint) (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word)
           (M : word -> option byte),
      ictxA v -> IAFP v RNG ->
      is_mode s = LENEXT -> lenext_factsA (ca_NI v) (ca_NO v) (ca_WN v) s c -> RINV (ca_NI v) (ca_NO v) r ->
      is_extra s = 0 ->
      LXREGA v (mkW s c r) R M ->
      4 <= ir_next r ->    
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R (zw ials_X0) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ arm_postA v (mkW s c r) M (arm_LENEXT ivar_16 (mkW s c r)) R' M' pc'
        /\ res_frameN v (mkW s c r) M (arm_LENEXT ivar_16 (mkW s c r)) M'.
End Stmts.
End FXG.
