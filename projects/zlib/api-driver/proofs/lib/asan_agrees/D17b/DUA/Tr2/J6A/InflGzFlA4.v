(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver world, the N-forms back: 1 `proj1 NPw` (the driver's NPA is the bound itself); 0 theorem(s) renamed _N with the lead's statements given back: - *)
(*                    driver (unpadded) world, fourth pass: input lower bounds 4 -> 0 (2 next, 0 index) *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped; ivar_ref -> ivar_16 (1) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzFlA4.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), H2 (              ,           ): FLAGS without a record, over EXTRA's core:
   arm_FLAGS_simAT_of : arm_EXTRA_coreAT -> InflArmT6a.arm_stmtA0T FLAGS.
   - disp_any: InflGzHdA9.hd_disp from any arm's start (the dispatch's entry, InflHead6a.ia_head_entry);
   - fl_bad_post: a BAD exit (flags := hold, frame 496 := next, strm->msg := the string, mode := BAD) to the dispatch;
   - fl_modeX: +0x21f8, mode := TIME, into TIME's loop entry (InflGzTmA5.tm_fromQ), frame 496 stale;
   - fl_okX: +0xdec after NEEDBITS(16) with the method and the reserved flags good, flags := hold, head = NULL, the
     header crc off or on (crc32(check, hbuf, 2)), then fl_modeX;
   - the model steps are U's InflGzFlM.arm_FLAGS_bad1 / _bad2 / _run / _leave; the state handed to TIME keeps pinvc
     (InflGzFlA3). 
   zlib 1.4 (mmap-port           ): fl_modeX and fl_okX take ENTRYA's frame-504 cell (S + 56) >> 3 where the 1.3.1
   text had x22; InflGzFlA1's 1.4 walks (ifl_t0 reads frame 504 and loads a4 := S + 16 for the crc test; CRC2 saves
   nothing in frame 16 and links ra; the return reloads t5 from frame 448); InflA_LlLib in place of InflA_ClR11a. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (*            11-15 AddrAStr not ported (                 ); d_inflate__str_2 = AddrA.d_inflate____str__2, d_inflate__str_4 = AddrA.d_inflate____str__4 by content (                               string and all dz bytes equal) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflGzFlM InflGzTmM InflGzLib InflArmLib6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA13. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzOsA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzOsA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzTmA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzTmA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzTmA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzFlA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzFlA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzFlA3.
(* HNE-2 A7 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6A Require InflNb6a.   (* HNE-2 A7 *)
Import ListNotations.
Local Open Scope Z_scope.
(*           (writer): #[local] (                   class A: new ports #[local] from the start) *)
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*                      (writer,              hand-over;      speed, proof only): [dlia] = lia first WITHOUT the context's
   disjunctions, iffs and (non-negation) implications, plain lia the fallback (         's      method): every goal lia
   proved is still proved. b9_speed2 (b9p3): Hh64 runs lia on Rb / Rhold first, Hw on X1 (LXA's wrap case list) first *)
Local Ltac clear_disj :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : ?A -> ?B |- _ =>
             lazymatch B with False => fail | _ => idtac end;
             lazymatch type of A with Prop => idtac | _ => fail end;
             lazymatch type of B with Prop => idtac | _ => fail end;
             clear H
         end.
Local Ltac dlia := first [ solve [ clear_disj; lia ] | lia ].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Lemma disp_FLAGS : forall flush w, is_mode (w_s w) = FLAGS -> dispatch ivar_16 flush w = arm_FLAGS w.
Proof. intros flush w H. cbv beta iota zeta delta [dispatch abind gs]. rewrite H. reflexivity. Qed.

Lemma ifl_A_eq : pca_arm FLAGS = ifl_A.
Proof. reflexivity. Qed.

(** the low 32 bits of swrap32 *)
Lemma swrap32_mod : forall z, swrap32 z mod 2 ^ 32 = z mod 2 ^ 32.
Proof.
  intros z. unfold swrap32, wrap32, two31. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
  rewrite Zminus_mod, Z.mod_mod by lia. rewrite <- Zminus_mod. f_equal. lia.
Qed.

Lemma land_swrap32 : forall z k, 0 <= k < 2 ^ 32 -> Z.land k (Z.ones 32) = k -> Z.land (swrap32 z) k = Z.land z k.
Proof.
  intros z k Hk Hm. rewrite <- (land_mod32 (swrap32 z) k Hk Hm), swrap32_mod. exact (land_mod32 z k Hk Hm).
Qed.

Lemma bytes4_swrap32 : forall z, Z_to_le_bytes 4 (swrap32 z) = Z_to_le_bytes 4 z.
Proof.
  intros z. rewrite <- (Mem.Z_to_le_bytes_mod 4 (swrap32 z) 32 ltac:(cbn; lia)), swrap32_mod.
  apply Mem.Z_to_le_bytes_mod. cbn; lia.
Qed.

Section P16.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Hypothesis XC : arm_EXTRA_coreAT.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation TOT0 := (ca_TOT0 v). Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FK := (ca_FK v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** flags := a 32-bit signed value in FLAGS keeps LXA *)
  Lemma LXA_flset : forall s c r f, LXA v (mkW s c r) -> is_mode s = FLAGS -> - 2 ^ 31 <= f < 2 ^ 31 ->
    LXA v (mkW (iset_flags s f) c r).
  Proof.
    intros s c r f HX Hm Hf. unfold LXA in *.
    cbn [w_s w_c w_r iset_flags is_wrap is_wbits is_mode is_flags is_havedict is_back] in *.
    destruct HX as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10).
    split; [exact X1|]. split; [exact X2|]. split; [exact X3|].
    split; [right; right; right; split; [exact (X10 Hm) | exact Hf]|].
    split; [exact X5|]. split; [exact X6|]. split; [exact X7|]. split; [exact X8|]. split; [exact X9 | exact X10].
  Qed.

  (** LXA across FLAGS's fields into TIME *)
  Lemma LXA_flX : forall s c r s' r', LXA v (mkW s c r) -> is_mode s = FLAGS ->
    is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_flags s' = is_flags s -> is_havedict s' = is_havedict s ->
    ir_in r' = ir_in r -> ir_ret r' = ir_ret r -> LXA v (mkW (iset_mode s' TIME) c r').
  Proof.
    intros s c r s' r' HX Hm E1 E2 E3 E4 Ei Er.
    pose proof HX as (_ & _ & _ & _ & _ & X6 & X7 & _). cbn [w_s w_c w_r] in X6, X7.
    apply (LXA_chg v s c r (iset_mode s' TIME) c r' HX); cbn [is_mode iset_mode is_wrap is_wbits is_flags is_havedict
                                                              is_back w_s w_c w_r];
      try rewrite Hm; try assumption.
    - unfold FLAGS, HEAD. discriminate.
    - unfold FLAGS, BAD. discriminate.
    - unfold live_modeA, TIME, SYNC. lia.
    - unfold bk_okA, TIME, LENEXT, DIST. split; intros E; discriminate E.
    - unfold TIME, FLAGS. discriminate.
    - rewrite Er. exact X6.
  Qed.

  (** InflGzHdA9.hd_disp from any start *)
  Lemma disp_any : forall (pc0 : Z) (w w' : iw) R M R1 M1,
    mstepsF s6a_segs RNG (mkst R (zw pc0) M s6a_rom) (mkst R1 (zw pca_disp) M1 s6a_rom) ->
    LMEMA v w' M1 -> LXA v w' -> LFIXA v R1 ->
    getr R1 27 = zw (ir_have (w_r w')) -> getr R1 20 = zw (ir_hold (w_r w')) -> getr R1 19 = zw (ir_bits (w_r w')) ->
    getr R1 29 = zw (ir_left (w_r w')) ->
    HEAD <= is_mode (w_s w') <= MEM -> 0 <= ir_put (w_r w') <= NO -> 0 <= ir_next (w_r w') <= NI ->
    same_blocksA (w_s w) (w_s w') -> ir_put (w_r w') = ir_put (w_r w) -> MFRAMEA v (ir_put (w_r w)) (ir_put (w_r w)) M M1 ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw pc0) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w M (ARun tt w') R' M' pc'.
  Proof using C FP.
    intros pc0 w w' R M R1 M1 MS1 HM1 HX1 HF1 G24 G26 G19 G30 Hmd Hput Hnx SB Ep MF1.
    destruct (ia_head_entry v C RNG w' R1 M1 FP HM1 HX1 HF1 G24 G26 G19 G30 Hmd Hput Hnx) as (R2 & M2 & MS2 & HE2 & MF2).
    exists R2, M2, (pca_arm (is_mode (w_s w'))).
    split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
    cbn [arm_postA]. split; [reflexivity|]. split; [exact HE2|]. split; [exact SB|].
    rewrite Ep. eapply MFRAMEA_trans; [exact MF1 | rewrite <- Ep; exact MF2].
  Qed.

  (** a BAD exit: flags := hold, frame 496 := next, strm->msg := a, mode := BAD, at the dispatch *)
  Lemma fl_bad_post : forall (w0 : iw) (M0 : word -> option byte) (R0 : bvmap 5 word) s c r1 n0 M R2 m a,
    mstepsF s6a_segs RNG (mkst R0 (zw (pca_arm FLAGS)) M0 s6a_rom)
      (mkst R2 (zw pca_disp)
         (wbytes (wbytes (wbytes (wbytes M (zw (S + 28)) (Z_to_le_bytes 4 (ir_hold r1))) (zw (FA + 496))
                                 (Z_to_le_bytes 8 (I0 + ir_next r1))) (zw (ZP + 48)) (Z_to_le_bytes 8 a))
                 (zw (S + 8)) (Z_to_le_bytes 4 16209)) s6a_rom) ->
    LMEMA v (mkW s c (irset_next r1 n0)) M -> LXA v (mkW s c r1) -> is_mode s = FLAGS -> RGA v (mkW s c r1) ->
    LFIXA v R2 -> getr R2 27 = zw (ir_have r1) -> getr R2 20 = zw (ir_hold r1) -> getr R2 19 = zw (ir_bits r1) ->
    getr R2 29 = zw (ir_left r1) ->
    MsgA.msgA_ok m a -> -1 <= m <= 27 ->
    same_blocksA (w_s w0) s -> MFRAMEA v (ir_put (w_r w0)) (ir_put (w_r w0)) M0 M -> ir_put r1 = ir_put (w_r w0) ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R0 (zw (pca_arm FLAGS)) M0 s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w0 M0
           (ARun tt (mkW (iset_mode (iset_flags s (swrap32 (ir_hold r1))) BAD) (icset_msg c m) r1)) R' M' pc'.
  Proof using C FP.
    intros w0 M0 R0 s c r1 n0 M R2 m a MS HM HX Hm RG HF G24 G26 G19 G30 OK Hmsg SB0 MF0 Ep.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_sep_facts v C)
      as (DZF' & DSF' & DZS' & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    assert (Hput : 0 <= ir_put (irset_next r1 n0) <= NO) by (cbn [ir_put irset_next]; lia).
    pose proof (lmemA_upd_flags v (mkW s c (irset_next r1 n0)) M (swrap32 (ir_hold r1)) C HM Hput) as K1.
    cbn [wset_s w_s] in K1. rewrite bytes4_swrap32 in K1.
    pose proof (lmemA_next v (mkW (iset_flags s (swrap32 (ir_hold r1))) c (irset_next r1 n0)) r1 _ C K1
                  eq_refl eq_refl eq_refl Hput) as K2.
    cbn [wset_r] in K2.
    pose proof (lmemA_msg v _ _ m a C K2 ltac:(cbn [w_r wset_r wset_c wset_s]; lia) OK) as K3. cbn [wset_c w_c] in K3.
    pose proof (lmemA_upd_mode v _ _ BAD C K3 ltac:(cbn [w_r wset_r wset_c wset_s]; lia)) as K4. cbn [wset_s w_s] in K4.
    pose proof (LXA_hbad v (iset_flags s (swrap32 (ir_hold r1))) c r1 m
                  (LXA_flset s c r1 _ HX Hm (swrap32_range _)) Hmsg) as HX4.
    apply (disp_any (pca_arm FLAGS) w0 _ R0 M0 R2 _ MS K4 HX4 HF G24 G26 G19 G30).
    - cbn [w_s w_c wset_s wset_c is_mode iset_mode]. unfold HEAD, BAD, MEM. first [lia | match goal with |- ?G => idtac "MDGOAL" G end; fail].
    - cbn [w_r w_s w_c wset_r wset_s wset_c]. lia.
    - cbn [w_r w_s w_c wset_r wset_s wset_c]. lia.
    - cbn [w_s w_c wset_s wset_c wset_r]. eapply sbA_trans; [exact SB0 |]. unfold same_blocksA.
      cbn [iset_mode iset_flags is_self_blk is_window_blk is_wbits]. repeat split; reflexivity.
    - cbn [w_r w_s w_c wset_r wset_s wset_c]. exact Ep.
    - eapply MFRAMEA_trans; [exact MF0 |].
      eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia]].
      eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; right; lia]].
      eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; left; lia]].
      apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia].
  Qed.

  (** from +0x21f8: mode := TIME, then TIME's loop entry *)
  Lemma fl_modeX : forall (w0 : iw) (M0 : word -> option byte) s1 c r1 n0 R M,
    Ck6aStmt.ck_tabs_shz0 M -> ca_hd v = 0 -> is_mode s1 = FLAGS ->
    LMEMA v (mkW s1 c (irset_next r1 n0)) M -> cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    LXA v (mkW s1 c r1) -> LFIXA v R -> RGA v (mkW s1 c r1) ->
    getr R 26 = zw (I0 + ir_next r1) -> getr R 27 = zw (ir_have r1) -> getr R 29 = zw (ir_left r1) ->
    cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
    pinvc NI NO WN TOT0 (mkW (iset_mode s1 TIME) c (irset_bits (irset_hold r1 0) 0)) ->
    same_blocksA (w_s w0) s1 -> MFRAMEA v (ir_put (w_r w0)) (ir_put r1) M0 M -> 0 <= ir_put (w_r w0) ->
    0 <= ir_next r1 ->   (* HNE-2 A7: next past the pad *)
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw ifl_F) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w0 M0 (arm_TIME (mkW (iset_mode s1 TIME) c (irset_bits (irset_hold r1 0) 0))) R' M' pc'.
  Proof using C FP XC.
    intros w0 M0 s1 c r1 n0 R M T HD0 Hm HM C504 HX HF RG G21 G24 G30 G1 PIe SB0 MF0 Hp0 N4.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof F22 as F22'. rewrite ShadowSym.shadow_of_div in F22'. unfold SHB in F22'.
    pose proof (la_sh _ _ _ HM) as (Zs & _).
    pose proof (la_map_S _ _ _ HM) as MS. unfold mapped in MS.
    pose proof (ia_fs v _ _ 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    destruct (ifl_mode M R FA S F9 F7 F22' HFA HS HSa AmS Zs C488 ltac:(intros y Hy; apply MS; lia) RNG FpF FpS FpSs)
      as (R2 & MS2 & B19 & B26 & FR2).
    assert (Hput1 : 0 <= ir_put (irset_next r1 n0) <= NO) by (cbn [ir_put irset_next]; lia).
    pose proof (lmemA_upd_mode v (mkW s1 c (irset_next r1 n0)) M TIME C HM Hput1) as HM1.
    cbn [wset_s w_s] in HM1.
    pose proof (lmemA_rset v (mkW (iset_mode s1 TIME) c (irset_next r1 n0))
                  (irset_next (irset_bits (irset_hold r1 0) 0) n0) _ HM1 eq_refl eq_refl eq_refl eq_refl) as HM2.
    cbn [wset_r] in HM2.
    set (M1 := wbytes M (zw (S + 8)) (Z_to_le_bytes 4 16182)) in *.
    assert (T1 : ck_tabs_shz0 M1)
      by (exact (ck_tabs_w v C M (S + 8) (Z_to_le_bytes 4 16182) T ltac:(lia) ltac:(cbn; lia)
                   ltac:(intros x Hx; cbn in Hx; right; right; right; lia))).
    assert (C504_1 : cell s6a_segs M1 (FA + 488) 8 (Z.shiftr (S + 108) 3))
      by (unfold M1; apply cell_write_other; [exact C504 | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
    assert (C504n_1 : cell s6a_segs M1 (FA + 504) 8 (Z.shiftr (S + 56) 3))
      by (unfold M1; apply cell_write_other; [exact G1 | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
    assert (MF1 : MFRAMEA v (ir_put (w_r w0)) (ir_put r1) M0 M1).
    { eapply MFRAMEA_trans; [exact MF0 |].
      apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia]. }
    destruct (tm_fromQ v C RNG FP XC w0 M0 (iset_mode s1 TIME) c (irset_bits (irset_hold r1 0) 0) n0 R2 M1
                T1 HD0 eq_refl HM2 C504_1
                (LXA_flX s1 c r1 s1 _ HX Hm eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
                ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                ltac:(unfold LVARSA; cbn [w_r ir_next ir_have ir_hold ir_bits ir_left irset_bits irset_hold];
                      iaA_keepr; repeat split; assumption)
                C504n_1 PIe ltac:(cbn [ir_bits irset_bits]; lia)
                ltac:(eapply sbA_trans; [exact SB0 |]; unfold same_blocksA;
                      cbn [iset_mode is_self_blk is_window_blk is_wbits]; repeat split; reflexivity)
                ltac:(cbn [ir_put irset_bits irset_hold]; exact MF1) Hp0 ltac:(InflArmN6a.a7nb))
      as (R3 & M3 & pc3 & MS3 & POST).
    exists R3, M3, pc3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3) | exact POST].
  Qed.

  (** from +0xdec after NEEDBITS(16), the method and the reserved flags good, no record *)
  Lemma fl_okX : forall (w0 : iw) (M0 : word -> option byte) s c r1 n0 R1 M,
    Ck6aStmt.ck_tabs_shz0 M -> ca_hd v = 0 -> is_mode s = FLAGS ->
    LMEMA v (mkW s c (irset_next r1 n0)) M -> cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
    LXA v (mkW s c r1) -> ose v (mkW s c r1) R1 ->
    ir_hold r1 mod 2 ^ 8 = 8 -> Z.land (ir_hold r1) 57344 = 0 ->
    pinvc NI NO WN TOT0 (mkW (iset_mode (InflGzFlM.fl_s2 s (ir_hold r1)) TIME) c (irset_bits (irset_hold r1 0) 0)) ->
    0 <= is_check s < 2 ^ 64 ->
    same_blocksA (w_s w0) s -> MFRAMEA v (ir_put (w_r w0)) (ir_put r1) M0 M -> 0 <= ir_put (w_r w0) ->
    0 <= ir_next r1 ->   (* HNE-2 A7: next past the pad *)
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R1 (zw ifl_X) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w0 M0
           (arm_TIME (mkW (iset_mode (InflGzFlM.fl_s2 s (ir_hold r1)) TIME) c (irset_bits (irset_hold r1 0) 0)))
           R' M' pc'.
  Proof using C FP XC.
    intros w0 M0 s c r1 n0 R1 M T HD0 Hm HM C504 C504n HX HH Hm8 Hres PIe Hck SB0 MF0 Hp0 N4.
    pose proof HX as (X1 & _). cbn [w_s] in X1.
    pose proof HH as (HF & G21 & G24 & G26 & G19 & G30 & G1 & RG & B16).
    cbn [w_r] in G21, G24, G26, G19, G30, B16.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_sep_facts v C)
      as (DZF' & DSF' & DZS' & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & _). unfold IA_NFR in *.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rnf & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof F22 as F22'. rewrite ShadowSym.shadow_of_div in F22'. unfold SHB in F22'.
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (first [ solve [ clear - Rb Rhold; pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia ]
                | pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(dlia)); dlia ]).
    assert (Hput1 : 0 <= ir_put r1 <= NO) by lia.
    assert (Hw : 0 <= is_wrap s < 8) by (first [ solve [ clear - X1; lia ] | dlia ]).
    assert (D48 : 0 <= (S + 56) / 2 ^ 3 < 2 ^ 44).
    { pose proof AmS as AmS2. unfold LayoutA.amem_rng, SHB in AmS2.
      split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
    pose proof (la_sh _ _ _ HM) as (Zs & _).
    pose proof (la_map_S _ _ _ HM) as MS. unfold mapped in MS.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    (* flags := hold *)
    destruct (ifl_ok M R1 S (ir_hold r1) F25 F29 G26 HS HSa Hh64 AmS Zs ltac:(intros y Hy; apply MS; lia) RNG FpS FpSs
                Hm8 Hres) as (R2 & MS2 & FR2).
    set (s1 := iset_flags s (swrap32 (ir_hold r1))) in *.
    assert (Hput1' : 0 <= ir_put (irset_next r1 n0) <= NO) by (cbn [ir_put irset_next]; lia).
    pose proof (lmemA_upd_flags v (mkW s c (irset_next r1 n0)) M (swrap32 (ir_hold r1)) C HM Hput1') as HM1.
    cbn [wset_s w_s] in HM1. rewrite bytes4_swrap32 in HM1.
    set (M1 := wbytes M (zw (S + 28)) (Z_to_le_bytes 4 (ir_hold r1))) in HM1, MS2.
    pose proof (ck_tabs_w v C M (S + 28) (Z_to_le_bytes 4 (ir_hold r1)) T ltac:(lia) ltac:(cbn; lia)
                  ltac:(intros x Hx; cbn in Hx; right; right; right; lia)) as T1.
    fold M1 in T1.
    assert (C504_1 : cell s6a_segs M1 (FA + 488) 8 (Z.shiftr (S + 108) 3))
      by (unfold M1; apply cell_write_other; [exact C504 | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
    assert (C504n_1 : cell s6a_segs M1 (FA + 504) 8 (Z.shiftr (S + 56) 3))
      by (unfold M1; apply cell_write_other; [exact C504n | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
    assert (C504n_1' : cell s6a_segs M1 (FA + 504) 8 ((S + 56) / 2 ^ 3))
      by (rewrite <- Z.shiftr_div_pow2 by lia; exact C504n_1).
    assert (MF1 : MFRAMEA v (ir_put (w_r w0)) (ir_put r1) M0 M1).
    { eapply MFRAMEA_trans; [exact MF0 |].
      apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia]. }
    assert (HX1 : LXA v (mkW s1 c r1)) by exact (LXA_flset s c r1 _ HX Hm (swrap32_range _)).
    assert (Hm1 : is_mode s1 = FLAGS) by exact Hm.
    pose proof (la_sh _ _ _ HM1) as (Zs1 & _).
    pose proof (la_sc _ _ _ HM1) as Sc1.
    pose proof (isl_head s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Sc1) as C48. cbn [is_head iset_head w_s] in C48.
    rewrite HD0 in C48.
    pose proof (la_map_S _ _ _ HM1) as MS1'. unfold mapped in MS1'.
    (* head = NULL *)
    pose proof (ia_fs v _ _ 384 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C384.
    destruct (ifl_t0 M1 R2 FA S ltac:(iaA_keepr; exact F9) ltac:(iaA_keepr; exact F25) ltac:(iaA_keepr; exact F31)
                HFA HS HSa AmS Zs1 C504n_1' C384 RNG FpF FpS FpSs C48) as (R3 & MS3 & A14 & FR3).
    pose proof (isl_wrap s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Sc1) as CW4.
    cbn [is_wrap iset_head w_s] in CW4.
    assert (Cw : cell s6a_segs M1 (S + 16) 1 (is_wrap s)).
    { unfold cell in *. rewrite (rdn_firstn s6a_segs M1 4 (zw (S + 16)) _ 1 CW4) by lia.
      rewrite firstn_Z_to_le_bytes by lia. reflexivity. }
    assert (L512 : Z.land (swrap32 (ir_hold r1)) 512 = Z.land (ir_hold r1) 512)
      by (apply land_swrap32; [lia | reflexivity]).
    clear X1 DZF' DSF' DZS' DNZ DZS DZF.
    destruct (Z.eq_dec (Z.land (ir_hold r1) 512) 0) as [H512|H512];
      [| destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [H4|H4]].
    3: {
      (* the header crc on *)
      set (c1 := icrc32_upd (is_check s) [wrap8 (ir_hold r1); wrap8 (Z.shiftr (ir_hold r1) 8)]).
      assert (Efl : InflGzFlM.fl_s2 s (ir_hold r1) = iset_check s1 c1)
        by (unfold InflGzFlM.fl_s2, InflGzFlM.fl_s1, hcrc_on; fold s1; cbn [is_flags is_wrap s1 iset_flags];
            unfold s1; cbn [is_flags is_wrap iset_flags]; rewrite L512;
            rewrite (proj2 (Z.eqb_neq _ _) H512), (proj2 (Z.eqb_neq _ _) H4); reflexivity).
      rewrite Efl. rewrite Efl in PIe.
      assert (W8 : forall z, 0 <= wrap8 z < 256)
        by (intros z; rewrite wrap8_mod; change 256 with (2 ^ 8); apply Z.mod_pos_bound; lia).
      assert (Hc1 : 0 <= c1 < 2 ^ 64)
        by (unfold c1; apply InflateInvRun.icrc32_upd_range; constructor; [apply W8 | constructor; [apply W8 | constructor]]).
      pose proof (isl_check s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Sc1) as Cck.
      cbn [is_check iset_head w_s] in Cck.
      pose proof (ia_fs v _ _ 392 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C416.
      pose proof (ia_fs v _ _ 56 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C56.
      pose proof (la_map_f _ _ _ HM1) as MF'. unfold mapped in MF'.
      pose proof (la_map_N _ _ _ HM1) as MN. unfold mapped, IA_NFR in MN.
      assert (Hx : 0 <= I0 + ir_next r1 < 2 ^ 64) by dlia.
      assert (Hl : 0 <= ir_left r1 < 2 ^ 64) by lia.
      destruct (ifl_hc_on M1 R3 FA S (ir_hold r1) (is_wrap s) ltac:(iaA_keepr; exact F9) ltac:(iaA_keepr; exact F25)
                  ltac:(iaA_keepr; exact G26) A14 HFA HFAa HS HSa Hh64 Hw DS AmS AmF Zs1 Cw RNG FpF FpS FpSs
                  NF (ir_left r1) (is_check s)
                  ltac:(iaA_keepr; exact G30) Hl Hck ltac:(lia) ltac:(lia) DNS ltac:(lia) C416 C56 Cck
                  ltac:(intros y Hy; apply MN; lia) Rnf Am_N H512 H4)
        as (R4 & MS4 & K1 & K10 & K11 & K12 & K20 & K19 & K22 & FR4).
      set (d := Z_to_le_bytes 1 (ir_hold r1) ++ Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8)).
      pose proof (lmemA_hole v C _ _ (NF + 32) (Z_to_le_bytes 1 (ir_hold r1)) HM1 ltac:(lia) ltac:(cbn; lia) Hput1')
        as K2b.
      pose proof (lmemA_hole v C _ _ (NF + 33) (Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8)) K2b ltac:(lia) ltac:(cbn; lia)
                    Hput1') as HM2.
      set (M2 := wbytes (wbytes M1 (zw (NF + 32)) (Z_to_le_bytes 1 (ir_hold r1))) (zw (NF + 33))
                        (Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8)))
        in HM2, MS4.
      assert (T2 : ck_tabs_shz0 M2).
      { unfold M2.
        apply (ck_tabs_w v C); [| lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia].
        apply (ck_tabs_w v C); [exact T1 | lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]. }
      assert (Hrdn : rdn s6a_segs M2 (zw (NF + 32)) 2 = Some d).
      { unfold d. apply rdn2_cellsA; [lia | lia | |].
        - unfold M2. apply cell_write_other; [apply cell_write_same; [lia | cbn; lia] | lia | cbn; lia | lia | cbn; lia
                                             | left; cbn; lia].
        - unfold M2. replace (NF + 32 + 1) with (NF + 33) by lia. apply cell_write_same; [lia | cbn; lia]. }
      destruct (gz_crc_callA2 v C RNG FP _ R4 M2 d ifl_K (is_check s) T2 HM2 Hput1'
                  ltac:(apply ret_ok_even; reflexivity) Hck ltac:(unfold d; cbn; lia) Hrdn K1 ltac:(iaA_keepr; exact F2)
                  K10 K11 K12)
        as (R5 & M3 & MS5 & A10 & A2 & FR5 & HM3 & MF3 & T3 & AG).
      assert (A10' : getr R5 10 = zw c1).
      { rewrite A10. unfold c1, d. do 2 f_equal. rewrite !wrap8_mod, Z.shiftr_div_pow2 by lia.
        exact (InflGzLib.bytes2_val _ _). }
      pose proof (la_sh _ _ _ HM3) as (Zs3 & _).
      pose proof (ia_fs v _ _ 408 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C424.
      pose proof (ia_fs v _ _ 416 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C432.
      pose proof (ia_fs v _ _ 456 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C440.
      pose proof (ia_fs v _ _ 448 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C456.
      rewrite ShadowSym.shadow_of_div in C456. unfold SHB in C456.
      pose proof (ia_fs v _ _ 464 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C472.
      pose proof (ia_fs v _ _ 480 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C480.
      pose proof (la_map_S _ _ _ HM3) as MS3'. unfold mapped in MS3'.
      destruct (ifl_hc_ret M3 R5 FA S FK c1 (ir_left r1)
                  ltac:(iaA_keepr; exact F9) ltac:(iaA_keepr; exact F25) A10' ltac:(iaA_keepr; exact K19)
                  ltac:(iaA_keepr; exact K20) ltac:(iaA_keepr; exact K22)
                  HFA HS HSa (ia_FK _ C) Hc1 Hl DS AmS Zs3 C424 C432 C440 C456 C472 C480
                  ltac:(intros y Hy; apply MS3'; lia) RNG FpF FpS FpSs)
        as (R6 & MS6 & B10 & B7 & B30 & B29 & B28 & B31 & B22 & FR6).
      pose proof (lmemA_upd_check v _ M3 c1 C HM3 Hput1') as HM4. cbn [wset_s w_s] in HM4.
      pose proof (ck_tabs_w v C M3 (S + 40) (Z_to_le_bytes 8 c1) T3 ltac:(lia) ltac:(cbn; lia)
                    ltac:(intros x' Hx'; cbn in Hx'; right; right; right; lia)) as T4.
      assert (C504_4 : cell s6a_segs (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 c1)) (FA + 488) 8 (Z.shiftr (S + 108) 3)).
      { apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply (frame_cell_call v C M2 M3 488 8%nat _ AG ltac:(lia) ltac:(lia)). unfold M2.
        apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply cell_write_other; [exact C504_1 | lia | cbn; lia | lia | cbn; lia | cbn; lia]. }
      assert (C504n_4 : cell s6a_segs (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 c1)) (FA + 504) 8 (Z.shiftr (S + 56) 3)).
      { apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply (frame_cell_call v C M2 M3 504 8%nat _ AG ltac:(lia) ltac:(lia)). unfold M2.
        apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply cell_write_other; [exact C504n_1 | lia | cbn; lia | lia | cbn; lia | cbn; lia]. }
      assert (MF4 : MFRAMEA v (ir_put (w_r w0)) (ir_put r1) M0 (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 c1))).
      { eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; right; right; left; lia]].
        eapply MFRAMEA_trans; [| exact (MF3 (ir_put r1))].
        eapply MFRAMEA_trans; [exact MF1 |]. unfold M2.
        eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]].
        apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]. }
      destruct (fl_modeX w0 M0 (iset_check s1 c1) c r1 n0 R6 _ T4 HD0 ltac:(cbn [is_mode iset_check]; exact Hm1) HM4
                  C504_4 ltac:(exact HX1)
                  ltac:(apply (LFIXA_rest v R1 R6 HF);
                        first [assumption | (iaA_keepr; reflexivity) | (iaA_keepr; assumption)])
                  ltac:(exact RG)
                  ltac:(iaA_keepr; exact G21) ltac:(iaA_keepr; exact G24) B30 C504n_4
                  PIe
                  ltac:(eapply sbA_trans; [exact SB0 |]; unfold same_blocksA, s1;
                        cbn [iset_check iset_flags is_self_blk is_window_blk is_wbits]; repeat split; reflexivity)
                  MF4 Hp0 ltac:(InflArmN6a.a7nb))
        as (R7 & M7 & pc7 & MS7 & POST).
      exists R7, M7, pc7. split; [| exact POST].
      exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3
               (mstepsF_trans s6a_segs RNG _ _ _ MS4 (mstepsF_trans s6a_segs RNG _ _ _ MS5
                 (mstepsF_trans s6a_segs RNG _ _ _ MS6 MS7))))). }
    all: assert (Efl : InflGzFlM.fl_s2 s (ir_hold r1) = s1)
           by (unfold InflGzFlM.fl_s2, InflGzFlM.fl_s1, hcrc_on; fold s1; unfold s1; cbn [is_flags is_wrap iset_flags];
               rewrite L512;
               first [rewrite (proj2 (Z.eqb_eq _ _) H512) | rewrite (proj2 (Z.eqb_eq _ _) H4), andb_false_r];
               reflexivity).
    all: rewrite Efl; rewrite Efl in PIe.
    all: assert (MS4 : exists R4, mstepsF s6a_segs RNG (mkst R3 (zw ifl_C) M1 s6a_rom) (mkst R4 (zw ifl_F) M1 s6a_rom)
                         /\ (forall q, reg_in q [11; 13]%bv = false -> getr R4 q = getr R3 q)).
    1: { destruct (ifl_hc_off M1 R3 FA S (ir_hold r1) ltac:(iaA_keepr; exact G26) Hh64 RNG H512)
           as (R4 & MS4 & FR4).
         exists R4. split; [exact MS4|].
         intros q Hq. apply FR4. eapply reg_in_sub; [| exact Hq]; reflexivity. }
    2: { destruct (ifl_hc_w0 M1 R3 FA S (ir_hold r1) (is_wrap s) ltac:(iaA_keepr; exact F25) ltac:(iaA_keepr; exact G26)
                     A14 HS HSa Hh64 Hw AmS Zs1 Cw RNG FpS FpSs H512 H4) as (R4 & MS4 & FR4).
         exists R4. split; [exact MS4|].
         intros q Hq. apply FR4. eapply reg_in_sub; [| exact Hq]; reflexivity. }
    all: destruct MS4 as (R4 & MS4 & FR4).
    all: destruct (fl_modeX w0 M0 s1 c r1 n0 R4 M1 T1 HD0 Hm1 HM1 C504_1 HX1
                     ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption) RG
                     ltac:(iaA_keepr; exact G21) ltac:(iaA_keepr; exact G24) ltac:(iaA_keepr; exact G30)
                     C504n_1 PIe
                     ltac:(eapply sbA_trans; [exact SB0 |]; unfold same_blocksA, s1;
                           cbn [iset_flags is_self_blk is_window_blk is_wbits]; repeat split; reflexivity)
                     MF1 Hp0 ltac:(InflArmN6a.a7nb))
           as (R5 & M5 & pc5 & MS5 & POST).
    all: exists R5, M5, pc5.
    all: split; [| exact POST].
    all: exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3
                  (mstepsF_trans s6a_segs RNG _ _ _ MS4 MS5))).
  Qed.

  (** the two BAD exits from +0xdec (after NEEDBITS(16)), to the dispatch *)
  Lemma fl_badX : forall (w0 : iw) (M0 : word -> option byte) (R0 : bvmap 5 word) s c r1 n0 R1 M,
    mstepsF s6a_segs RNG (mkst R0 (zw (pca_arm FLAGS)) M0 s6a_rom) (mkst R1 (zw ifl_X) M s6a_rom) ->
    LMEMA v (mkW s c (irset_next r1 n0)) M -> LXA v (mkW s c r1) -> is_mode s = FLAGS -> ose v (mkW s c r1) R1 ->
    same_blocksA (w_s w0) s -> MFRAMEA v (ir_put (w_r w0)) (ir_put (w_r w0)) M0 M -> ir_put r1 = ir_put (w_r w0) ->
    (ir_hold r1 mod 2 ^ 8 <> 8 ->
     exists R' M' pc',
       mstepsF s6a_segs RNG (mkst R0 (zw (pca_arm FLAGS)) M0 s6a_rom) (mkst R' (zw pc') M' s6a_rom)
       /\ arm_postA v w0 M0
            (ARun tt (mkW (iset_mode (iset_flags s (swrap32 (ir_hold r1))) BAD)
                          (icset_msg c MSG_unknown_compression_method) r1)) R' M' pc')
    /\ (ir_hold r1 mod 2 ^ 8 = 8 -> Z.land (ir_hold r1) 57344 <> 0 ->
        exists R' M' pc',
          mstepsF s6a_segs RNG (mkst R0 (zw (pca_arm FLAGS)) M0 s6a_rom) (mkst R' (zw pc') M' s6a_rom)
          /\ arm_postA v w0 M0
               (ARun tt (mkW (iset_mode (iset_flags s (swrap32 (ir_hold r1))) BAD)
                             (icset_msg c MSG_unknown_header_flags_set) r1)) R' M' pc').
  Proof using C FP.
    intros w0 M0 R0 s c r1 n0 R1 M MS0 HM HX Hm HH SB0 MF0 Ep.
    pose proof HH as (HF & G21 & G24 & G26 & G19 & G30 & G1 & RG & B16).
    cbn [w_r] in G21, G24, G26, G19, G30, B16.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof F22 as F22'. rewrite ShadowSym.shadow_of_div in F22'. unfold SHB in F22'.
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (first [ solve [ clear - Rb Rhold; pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia ]
                | pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(dlia)); dlia ]).
    pose proof (la_sh _ _ _ HM) as (Zs & _).
    pose proof (la_map_S _ _ _ HM) as MS. unfold mapped in MS.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    assert (Hput : 0 <= ir_put (irset_next r1 n0) <= NO) by (cbn [ir_put irset_next]; lia).
    pose proof (lmemA_upd_flags v (mkW s c (irset_next r1 n0)) M (swrap32 (ir_hold r1)) C HM Hput) as K1.
    cbn [wset_s w_s] in K1. rewrite bytes4_swrap32 in K1.
    set (M1 := wbytes M (zw (S + 28)) (Z_to_le_bytes 4 (ir_hold r1))) in K1.
    pose proof (ia_fs v _ _ 224 _ K1 ltac:(unfold ia_fslots; ia_inl)) as C224.
    pose proof (ia_fs v _ _ 472 _ K1 ltac:(unfold ia_fslots; ia_inl)) as C488.
    pose proof (la_sh _ _ _ K1) as (Zs1 & Zz1 & _).
    pose proof (la_map_S _ _ _ K1) as MS1. unfold mapped in MS1.
    pose proof (la_map_Z _ _ _ K1) as MZ1. unfold mapped in MZ1.
    pose proof (la_map_f _ _ _ K1) as MF1. unfold mapped in MF1.
    assert (MF0' : MFRAMEA v (ir_put (w_r w0)) (ir_put (w_r w0)) M0 M) by exact MF0.
    assert (POST : forall m a R2,
      mstepsF s6a_segs RNG (mkst R1 (zw ifl_X) M s6a_rom)
        (mkst R2 (zw pca_disp)
           (wbytes (wbytes (wbytes M1 (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r1))) (zw (ZP + 48))
                           (Z_to_le_bytes 8 a)) (zw (S + 8)) (Z_to_le_bytes 4 16209)) s6a_rom) ->
      (forall q, reg_in q [11; 12]%bv = false -> getr R2 q = getr R1 q) ->
      MsgA.msgA_ok m a -> -1 <= m <= 27 ->
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R0 (zw (pca_arm FLAGS)) M0 s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ arm_postA v w0 M0 (ARun tt (mkW (iset_mode (iset_flags s (swrap32 (ir_hold r1))) BAD) (icset_msg c m) r1))
             R' M' pc').
    { intros m a R2 MS2 FR2 OK Hmsg.
      apply (fl_bad_post w0 M0 R0 s c r1 n0 M R2 m a (mstepsF_trans s6a_segs RNG _ _ _ MS0 MS2) HM HX Hm RG);
        [unfold LFIXA; iaA_keepr; repeat split; assumption | iaA_keepr; exact G24 | iaA_keepr; exact G26
        | iaA_keepr; exact G19 | iaA_keepr; exact G30 | exact OK | exact Hmsg | exact SB0 | exact MF0 | exact Ep]. }
    split.
    - intros M8.
      destruct (ifl_bm M R1 S (ir_hold r1) F25 F29 G26 HS HSa Hh64 AmS Zs ltac:(intros y Hy; apply MS; lia) RNG FpS FpSs
                  M8) as (R2 & MS2 & FR2).
      fold M1 in MS2.
      destruct (ifl_bad_m M1 R2 FA S ZP (I0 + ir_next r1) ltac:(iaA_keepr; exact F9) ltac:(iaA_keepr; exact F25)
                  ltac:(iaA_keepr; exact G21) ltac:(iaA_keepr; exact F22') ltac:(iaA_keepr; exact F7)
                  HFA HFAa HS HSa HZ HZa ltac:(lia) DS DZS DZF AmS AmZ AmF Zs1 Zz1 C224 C488
                  ltac:(intros y Hy; apply MF1; lia) ltac:(intros y Hy; apply MS1; lia) ltac:(intros y Hy; apply MZ1; lia)
                  RNG FpF FpS FpSs FpZ FpZs)
        as (R3 & MS3 & FR3).
      apply (POST MSG_unknown_compression_method AddrA.d_inflate____str__2 R3
               (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)).
      + intros q Hq. rewrite (FR3 q Hq). exact (FR2 q Hq).
      + right. vm_compute. repeat (first [left; reflexivity | right]).
      + unfold MSG_unknown_compression_method. lia.
    - intros M8 Hres.
      destruct (ifl_bf M R1 S (ir_hold r1) F25 F29 G26 HS HSa Hh64 AmS Zs ltac:(intros y Hy; apply MS; lia) RNG FpS FpSs
                  M8 Hres) as (R2 & MS2 & FR2).
      fold M1 in MS2.
      destruct (ifl_bad_f M1 R2 FA S ZP (I0 + ir_next r1) ltac:(iaA_keepr; exact F9) ltac:(iaA_keepr; exact F25)
                  ltac:(iaA_keepr; exact G21) ltac:(iaA_keepr; exact F22') ltac:(iaA_keepr; exact F7)
                  HFA HFAa HS HSa HZ HZa ltac:(lia) DS DZS DZF AmS AmZ AmF Zs1 Zz1 C224 C488
                  ltac:(intros y Hy; apply MF1; lia) ltac:(intros y Hy; apply MS1; lia) ltac:(intros y Hy; apply MZ1; lia)
                  RNG FpF FpS FpSs FpZ FpZs)
        as (R3 & MS3 & FR3).
      apply (POST MSG_unknown_header_flags_set AddrA.d_inflate____str__4 R3
               (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)).
      + intros q Hq. rewrite (FR3 q Hq). exact (FR2 q Hq).
      + right. vm_compute. repeat (first [left; reflexivity | right]).
      + unfold MSG_unknown_header_flags_set. lia.
  Qed.
End P16.

Theorem arm_FLAGS_simAT_of : arm_EXTRA_coreAT -> InflArmN6a.arm_stmtA0TN FLAGS.
Proof.
  intros XC. unfold InflArmN6a.arm_stmtA0TN. intros v RNG w R M NPw T HD0 C FP Hm HE PI.
  pose proof (NPw : 0 <= ir_next (w_r w)) as N4.   (* HNE-2 A7 *)
  destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (disp_FLAGS (ca_flush v) (mkW s c r) Hm).
  pose proof HE as (HM & HX & (HF & HV & H27 & _) & C504 & C504n).
  pose proof (RGA_of_pinvc v _ PI N4) as RG.
  pose proof RG as (_ & _ & _ & _ & _ & _ & Rput & _). cbn [w_s w_c w_r] in Rput.
  pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
  assert (NI32 : 0 <= ca_NI v < 2 ^ 32) by lia. assert (NO32 : 0 <= ca_NO v < 2 ^ 32) by lia.
  destruct (ifl_nb v C RNG FP s c r R M HM HF HV RG)
    as (R1 & r1 & [(HN & MS1 & HH) | (HN & MS1 & LR)] & Ep & Eo & Er & Ei & El).
  2: { rewrite (InflGzFlM.arm_FLAGS_leave s c r (mkW s c r1) HN).
       destruct HE as (HM' & HX' & _ & C504' & _).
       exists R1, M, pca_leave.
       split; [rewrite ifl_A_eq; exact MS1|].
       cbn [arm_postA]. split; [reflexivity|].
       split; [| cbn [w_r]; rewrite Ep; apply mfA_refl].
       unfold loop_postA.
       split; [exact (lmemAn_N v _ _ (lmemAn_rset v (mkW s c r) r1 M (lmemAn_of v _ _ HM' C504') Ep Eo Er))|].
       split; [exact (LXA_rset v (mkW s c r) r1 HX' Ei Er Eo El)|].
       split; [apply sbA_refl | exact LR]. }
  pose proof HH as (_ & _ & _ & _ & _ & _ & _ & RG1 & _).
  pose proof RG1 as (_ & _ & _ & Rb1 & Rhold1 & _). cbn [w_r] in Rb1, Rhold1.
  assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
    by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia).
  pose proof (lmemA_rset v (mkW s c r) (irset_next r1 (ir_next r)) M HM eq_refl Ep Eo Er) as HM1.
  cbn [wset_r] in HM1.
  pose proof (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El) as HX1.
  assert (L255 : Z.land (swrap32 (ir_hold r1)) 255 = ir_hold r1 mod 2 ^ 8).
  { rewrite land_swrap32 by first [lia | reflexivity]. change 255 with (Z.ones 8). apply Z.land_ones. lia. }
  assert (LRES : Z.land (swrap32 (ir_hold r1)) 57344 = Z.land (ir_hold r1) 57344)
    by (apply land_swrap32; [lia | reflexivity]).
  destruct (fl_badX v C RNG FP (mkW s c r) M R s c r1 (ir_next r) R1 M ltac:(rewrite ifl_A_eq; exact MS1) HM1 HX1 Hm HH
              ltac:(cbn [w_s]; apply sbA_refl) ltac:(cbn [w_r]; apply mfA_refl) ltac:(cbn [w_r]; exact Ep))
    as (BM & BF).
  destruct (Z.eq_dec (ir_hold r1 mod 2 ^ 8) 8) as [M8|M8].
  2: { rewrite (InflGzFlM.arm_FLAGS_bad1 s c r r1 HN ltac:(rewrite L255; exact M8)). unfold InflGzFlM.fl_s1.
       exact (BM M8). }
  destruct (Z.eq_dec (Z.land (ir_hold r1) 57344) 0) as [F0|F0].
  2: { rewrite (InflGzFlM.arm_FLAGS_bad2 s c r r1 HN ltac:(rewrite L255; exact M8) ltac:(rewrite LRES; exact F0)).
       unfold InflGzFlM.fl_s1. exact (BF M8 F0). }
  rewrite (InflGzFlM.arm_FLAGS_run s c r r1 HN ltac:(rewrite L255; exact M8) ltac:(rewrite LRES; exact F0)).
  assert (Hck : 0 <= is_check s < 2 ^ 64).
  { pose proof PI as PI'. unfold pinvc in PI'. destruct PI' as (_ & PL & _).
    pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as (SR & _).
    unfold SRNGq in SR. cbn [w_s] in SR. destruct SR as (_ & _ & _ & _ & _ & _ & HC & _). exact HC. }
  destruct (fl_okX v C RNG FP XC (mkW s c r) M s c r1 (ir_next r) R1 M T HD0 Hm HM1 C504 C504n HX1 HH M8 F0
              (pinvc_fl_run _ _ _ _ NI32 NO32 s c r r1 PI Hm HN ltac:(rewrite L255; exact M8)
                 ltac:(rewrite LRES; exact F0)) Hck ltac:(cbn [w_s]; apply sbA_refl)
              ltac:(cbn [w_r]; rewrite Ep; apply mfA_refl) ltac:(cbn [w_r]; lia) ltac:(InflNb6a.a7nb_in HH))
    as (R2 & M2 & pc2 & MS2 & POST).
  exists R2, M2, pc2. split; [| exact POST].
  rewrite ifl_A_eq. exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2).
Qed.
End FXG.
