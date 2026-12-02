(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                         , after build a3d: + my 1.4 world's three code facts at the fall-throughs into CODELENS: LFIXA_W without t2 and with t6 = S + 108, ENTRYA_W over LMEMAN (frame 496 stale); itcall_ia and the arm statements unchanged *)
(*                    the      tree's InflA_G4Sa.v (md5                                 ) adjusted to the kind-(i) InflCtx6a (1.4 registers in LFIXA, ENTRYA's frame-504 cell) *)
(* ASan inflate() G4 (       ,           ; g-residue's        answer (A)): the statements G4's three arms (TABLE,
   LENLENS, CODELENS) prove, next to InflCtx6a r3's arm_stmtA.
   - arm_stmtA_H m HP: arm_stmtA m with an abstract heap fact `HP v RNG M` as one more premise and `HP v RNG M'` in the
     post. The three arms reach ASan inflate_table, whose contract (J6A/Callee6iaF.itable_run6aF) needs the heap;
     ictxA / LMEMA / IAFP stay heap-free.
   - itcall_ia v HP RNG: inflate_table's call in LMEMA's terms (the twin of                         ). Its frame:
     growth, and every byte outside the runtime's scratch ranges (ca_SCR), the callees' stack and its shadow and
     inflate_table's three state areas is kept.
   - MFRAMEA0: MFRAMEA without the scratch exception, the frame of an arm's own writes; HP_mf (a G4 Section
     hypothesis) keeps HP across it.
   - ENTRYA_W: ENTRYA without t3 / t4 (LFIXA) and ra / s11 (LREGA_arm). An arm entered by a fall-through after a
     call (CODELENS from LENLENS) is proved from it; arm_stmtA_W m HP is arm_stmtA_H m HP from ENTRYA_W, and gives
     arm_stmtA_H m HP by weakening. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast
  InflateArms Inflate InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InftreesCoverage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** ra and the caller-saved registers (J6A/Callee6ia.it_clob_a) *)
Definition it_clob_ia : list reg := (1 :: Callee6a.asan_mem_clob)%bv.

Section G4.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation R0 := (ca_R0 v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation P0 := (ca_P0 v). Local Abbreviation NF := (ca_NF v).
  Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  (** an arm's own writes: MFRAMEA's ranges, without the runtime's scratch ranges *)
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

  (** the registers at an arm entered by a fall-through after a call: LFIXA without t3 / t4, no ra / s11 (t6 stays:
      LENLENS's CODES call site reloads it, and a CODELENS that breaks to the dispatch before any PULL still holds it) *)
  (* zlib 1.4 (                 , in my 1.4 world; carried           ): no t2 (x7). The inflate_table call clobbers
     it and neither fall-through reloads it: after CODES (+0x15ac) the built path reloads a0 / ra / t5 / t6, after
     DISTS (+0x2df4) a0 / ra / t5 / t4 / t3 / t6 / s10; CODELENS sets t2 := s11 (+0x1708) before reading it. *)
  Definition LFIXA_W (R : bvmap 5 word) : Prop :=
    getr R 2 = zw CSP /\ getr R 8 = zw sp /\ getr R 9 = zw FA /\ getr R 18 = zw ZP /\ getr R 21 = zw SHB
    /\ getr R 25 = zw NF /\ getr R 24 = zw (shadow_of NF)
    /\ getr R 1 = zw (S + 8) /\ getr R 30 = zw (shadow_of (S + 8))
    /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4
    (* InflCtx6a r7: a0 = the fake frame (frame 432), reloaded by the calls' return paths *)
    /\ getr R 10 = zw (ca_FK v)
    (* g4-r2 (                 ,           's ask): t6 = S + 108. CODELENS never writes t6 and the dispatch after its
       missing-end-of-block exit stores t6 >> 3 to frame 488; LENLENS's CODES path reloads t6 from frame 464 *)
    /\ getr R 31 = zw (S + 108).
  (* zlib 1.4: LMEMAN (frame 496 stale). LENLENS keeps next in s10 and never stores it; CODELENS's entry (+0x165c,
     also the dispatch's target) stores s10 to frame 496 first. *)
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

  (** inflate_table's call in LMEMA's terms. LMEMA's scalars hold state->next (S + 160, as S + 1384 + 4 next) and
      lenbits / distbits (S + 136 / 124), which the call writes: the state before the call carries the arguments
      (next = nx, the bits field = bits), the state after it the results (it_state). The arrays' lengths and value
      bounds (sinv / SRNGq's ARRB, model facts LMEMA does not hold) and put's bound are premises; the post gives them
      for the call's codes / work. *)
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
        mstepsF s6a_segs RNG (mkst R (zw AddrA.f_inflate_table) M s6a_rom) (mkst R' ra M' s6a_rom)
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
        (* inflate()'s frame (slots, temporaries, save area): the arms read temporaries back after the call *)
        /\ (forall x : word, FA <= bv_unsigned x < sp -> M' x = M x)
        (* everything outside the scratch ranges, the callees' stack and its shadow, and the three state areas *)
        /\ (forall x : word, ~ in_franges (ca_SCR v) (bv_unsigned x) -> ~ (CS <= bv_unsigned x < CSP)
              -> ~ (shadow_of CS <= bv_unsigned x < shadow_of CS + Z.of_nat (nshz CS IA_CSTK))
              -> ~ in_franges [(S + 808, 7144 - 792); (S + 160, 8); (pb, 4)] (bv_unsigned x) -> M' x = M x)
           (* r2 (KEEP, g-residue): and keepA's bytes outside the three state areas (unit-d's fk_keep_out, the fake
              stack's fixed bytes across the heap) *)
           /\ (forall x : word, keepA v (bv_unsigned x)
                 -> ~ in_franges [(S + 808, 7144 - 792); (S + 160, 8); (pb, 4)] (bv_unsigned x) -> M' x = M x).
End G4.

(** ** The arm statements with the heap *)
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
