(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
 
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast
  InflateArms Inflate InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InftreesCoverage.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputCtxA.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition it_clob_ia : list reg := (1 :: Callee6a.asan_mem_clob)%bv.

Section G4.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation R0 := (ca_R0 v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation P0 := (ca_P0 v). Local Abbreviation NF := (ca_NF v).
  Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  Definition MFRAMEA0 (put0 put1 : Z) (M M' : word -> option byte) : Prop :=
    put0 <= put1
    /\ (forall x : word, M x <> None -> M' x <> None)
    /\ (forall x : word,
          ~ (FA <= bv_unsigned x < sp) -> ~ (NF + 32 <= bv_unsigned x < NF + 36) -> ~ (CS <= bv_unsigned x < CSP)
          -> ~ (shadow_of CS <= bv_unsigned x < shadow_of CS + Z.of_nat (nshz CS IA_CSTK))
          -> ~ (S <= bv_unsigned x < S + 7176) -> ~ (ZP <= bv_unsigned x < ZP + 112)
          -> ~ (P0 + put0 <= bv_unsigned x < P0 + put1)
          -> M' x = M x).

  Lemma MFRAMEA_of0 : forall put0 put1 M M', MFRAMEA0 put0 put1 M M' -> MFRAMEA v put0 put1 M M'.
  Proof.
    intros put0 put1 M M' (Hp & HG & HE). split; [exact Hp|]. split; [exact HG|].
    intros x A B C D E F G _. exact (HE x A B C D E F G).
  Qed.

  Definition LFIXA_W (R : bvmap 5 word) : Prop :=
    getr R 2 = zw CSP /\ getr R 8 = zw sp /\ getr R 9 = zw FA /\ getr R 18 = zw ZP /\ getr R 21 = zw SHB
    /\ getr R 25 = zw NF /\ getr R 24 = zw (shadow_of NF)
    /\ getr R 1 = zw (S + 8) /\ getr R 30 = zw (shadow_of (S + 8))
    /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4

    /\ getr R 10 = zw (ca_FK v)

    /\ getr R 31 = zw (S + 108).

  Definition ENTRYA_W (w : iw) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    LMEMAN v w M /\ LXA v w /\ LFIXA_W R /\ LVARSA v w R /\ cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3).

  Lemma LFIXA_W_of : forall R, LFIXA v R -> LFIXA_W R.
  Proof.
    intros R (A2 & A8 & A9 & A18 & A25 & A23 & A20 & A7 & A22 & A28 & A29 & A31 & A3 & A4 & A10).
    repeat split; assumption.
  Qed.
  Lemma ENTRYA_W_of : forall w R M, ENTRYA v w R M -> ENTRYA_W w R M.
  Proof.
    intros w R M (HM & HX & (HF & HV & _) & C504 & _). split; [exact (LMEMAN_of v w M HM)|]. split; [exact HX|].
    split; [exact (LFIXA_W_of R HF)|]. split; [exact HV | exact C504].
  Qed.

  Definition it_state (s : inflate_state) (lenb : bool) (r : Z * arr * Z * Z * arr) : inflate_state :=
    let s1 := iset_next (iset_codes s (Callee6i.it_tbl r)) (Callee6i.it_table r) in
    iset_work (if lenb then iset_lenbits s1 (Callee6i.it_bits r) else iset_distbits s1 (Callee6i.it_bits r))
              (Callee6i.it_work r).

  Definition itcall_ia (HP : (word -> option byte) -> Prop) (RNG : footprint) : Prop :=
    forall (w : iw) (M : word -> option byte) (R : bvmap 5 word) (ty : codetype) (lo codes nx bits pb : Z) (ra : word),
      LMEMA v w M -> HP M -> 0 <= ir_put (w_r w) <= ca_NO v ->
      arr_len (is_lens (w_s w)) = 320 -> arr_len (is_codes (w_s w)) = 1444 -> arr_len (is_work (w_s w)) = 288 ->
      ARRB (is_lens (w_s w)) (is_work (w_s w)) (is_codes (w_s w)) ->
      getr R 2 = zw CSP -> getr R 4 = getr R0 4 ->
      getr R 10 = zw (Callee6i.cty6 ty) -> getr R 11 = zw (S + 168 + 2 * lo) -> getr R 12 = zw codes ->
      getr R 13 = zw (S + 160) -> getr R 14 = zw pb -> getr R 15 = zw (S + 808) -> getr R 1 = ra -> ret_ok ra ->
      (pb = S + 136 /\ is_lenbits (w_s w) = bits \/ pb = S + 140 /\ is_distbits (w_s w) = bits) ->
      is_next (w_s w) = nx ->
      0 <= lo -> lo + codes <= 320 -> 0 <= codes <= 288 ->
      (forall s, 0 <= s < codes -> arr_get (is_lens (w_s w)) (lo + s) <= 15) ->
      (ty = CODES -> codes <= 19 /\ bits = 7 /\ (forall s, 0 <= s < codes -> arr_get (is_lens (w_s w)) (lo + s) <= 7)) ->
      (ty = DISTS -> codes <= 32) ->
      1 <= bits <= 15 -> 0 <= nx -> nx + InftreesCoverage.it_room ty <= 1444 ->
      let s := w_s w in
      let r := inflate_table ty (is_lens s) lo codes (is_codes s) nx bits (is_work s) in
      exists R' M',
        mstepsF s6a_segs RNG (mkst R (zw AddrAS.f_inflate_table) M s6a_rom) (mkst R' ra M' s6a_rom)
        /\ getr R' 10 = zw (Callee6i.it_ret r)
        /\ (Callee6i.it_ret r = 0 \/ Callee6i.it_ret r = 1 \/ Callee6i.it_ret r = -1)
        /\ (forall rg : reg, reg_in rg it_clob_ia = false -> getr R' rg = getr R rg)
        /\ LMEMA v (wset_s w (it_state s (pb =? S + 136) r)) M'
        /\ HP M'
        /\ (Callee6i.it_ret r = 0 ->
            1 <= Callee6i.it_bits r <= 15 /\ nx + 2 <= Callee6i.it_table r <= nx + InftreesCoverage.it_room ty)
        /\ arr_len (Callee6i.it_tbl r) = 1444 /\ arr_len (Callee6i.it_work r) = 288
        /\ ARRB (is_lens s) (Callee6i.it_work r) (Callee6i.it_tbl r)
        /\ (forall x : word, M x <> None -> M' x <> None)

        /\ (forall x : word, FA <= bv_unsigned x < sp -> M' x = M x)

        /\ (forall x : word, ~ in_franges (ca_SCR v) (bv_unsigned x) -> ~ (CS <= bv_unsigned x < CSP)
              -> ~ (shadow_of CS <= bv_unsigned x < shadow_of CS + Z.of_nat (nshz CS IA_CSTK))
              -> ~ in_franges [(S + 808, 7144 - 792); (S + 160, 8); (pb, 4)] (bv_unsigned x) -> M' x = M x)

           /\ (forall x : word, keepA v (bv_unsigned x)
                 -> ~ in_franges [(S + 808, 7144 - 792); (S + 160, 8); (pb, 4)] (bv_unsigned x) -> M' x = M x).
End G4.

Section Stmts.
  Definition arm_stmtA_H (m : Z) (HP : icvA -> footprint -> (word -> option byte) -> Prop) : Prop :=
    forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
      ictxA v -> IAFP v RNG ->
      is_mode (w_s w) = m ->
      ENTRYA v w R M ->
      pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
      HP v RNG M ->
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ arm_postA v w M (dispatch ivar_16 (ca_flush v) w) R' M' pc'
        /\ HP v RNG M'.

  Definition arm_stmtA_W (m : Z) (HP : icvA -> footprint -> (word -> option byte) -> Prop) : Prop :=
    forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
      ictxA v -> IAFP v RNG ->
      is_mode (w_s w) = m ->
      ENTRYA_W v w R M ->
      pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
      HP v RNG M ->
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ arm_postA v w M (dispatch ivar_16 (ca_flush v) w) R' M' pc'
        /\ HP v RNG M'.

  Lemma arm_stmtA_H_of_W : forall m HP, arm_stmtA_W m HP -> arm_stmtA_H m HP.
  Proof.
    intros m HP H v RNG w R M C FP Hm HE Hp HH. exact (H v RNG w R M C FP Hm (ENTRYA_W_of v w R M HE) Hp HH).
  Qed.

  Lemma arm_stmtA_of_H : forall m, arm_stmtA_H m (fun _ _ _ => True) -> arm_stmtA m.
  Proof.
    intros m H v RNG w R M C FP Hm HE Hp. destruct (H v RNG w R M C FP Hm HE Hp I) as (R' & M' & pc' & MS & P & _).
    exists R', M', pc'. split; [exact MS | exact P].
  Qed.
End Stmts.
End FXG.
