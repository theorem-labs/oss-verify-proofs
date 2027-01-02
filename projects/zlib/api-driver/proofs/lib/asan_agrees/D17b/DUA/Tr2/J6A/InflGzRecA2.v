(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ASan inflate(), H2 (              ,           ): EXLEN's seam into EXTRA with the gz_header record.
   - harm_EXTRA_coreAT: the record twin of InflGzExlA5.arm_EXTRA_coreAT (                fine): ca_hd v <> 0, hctxA,
     hrepA6, post harm_postA over dispatch_h's EXTRA step;
   - hres_put_le: the put after one dispatch_h step is within the output (from the model: InfcLoop.dispatch_okc and
     InflHdLoop.hstep_rel, as InflHdLoopA.hloop_simA_n does), harm_postA_chain's bound;
   - exl_X_h: from +0x1fd8 (mode := EXTRA, then the record core), any arm entry w0 / g0 / M0 before it, composed by
            's InflHdChainA.harm_postA_chain. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InfcLoop InflateHmBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflHdS InflHd2 InflHdLoop.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdChainA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA13. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA5.
(* zlib 1.4 (                  , as       's 1.4 InflGzExlA5): InflA_LlLib in place of InflA_ClR11a; HNE-2 A7 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition harm_EXTRA_coreAT : Prop :=
  forall (v : icvA) (RNG : footprint) (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word)
         (M : word -> option byte) (hb : hbufsA) (g : gz_header),
    Ck6aStmt.ck_tabs_shz0 M -> ictxA v -> IAFP v RNG -> ca_hd v <> 0 -> hctxA v RNG hb g -> is_mode s = EXTRA ->
    LMEMAn v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R ->
    (* zlib 1.4 (as InflGzExlA5.arm_EXTRA_coreAT): ENTRYA's frame-504 cell, where 1.3.1 had x1 *)
    cell s6a_segs M (fa_ofA (ca_sp v) + 504) 8 (Z.shiftr (ca_S v + 56) 3) ->
    pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) (mkW s c r) ->
    0 <= ir_next r ->   (* HNE-2 A7: next past the pad *)
    hrepA6 M (ca_hd v) hb g ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm EXTRA)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ harm_postA v (mkW s c r) hb g M (dispatch_h ivar_16 (ca_flush v) (whd (mkW s c r) (ca_hd v), g)) R' M' pc'.

Lemma dispatch_h_EXTRA' : forall flush s c r g H, is_mode s = EXTRA ->
  dispatch_h ivar_16 flush (whd (mkW s c r) H, g) = harm_EXTRA (mkW (iset_head s H) c r, g).
Proof.
  intros flush s c r g H Hm. unfold dispatch_h, hbind, hgs. unfold whd. cbn [fst w_s].
  replace (is_mode (iset_head s H)) with EXTRA by (destruct s; cbn in *; symmetry; exact Hm).
  reflexivity.
Qed.

(** the put after one header step stays within the output *)
Lemma hres_put_le : forall flush NI NO WN TOT0 u g H, 0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 -> is_head (w_s u) = H ->
  pinvc NI NO WN TOT0 (whd u 0) -> ir_put (w_r (fst (InflHdS.hres_w (dispatch_h ivar_16 flush (u, g))))) <= NO.
Proof.
  intros flush NI NO WN TOT0 u g H NI32 NO32 Hh P.
  destruct (InfcLoop.dispatch_okc ivar_16 flush NI NO WN TOT0 NI32 NO32 (whd u 0) P) as [_ A].
  pose proof (InflHdLoop.apostc_res _ _ _ _ _ _ A) as (_ & PB).
  pose proof (InflHdLoop.hstep_rel ivar_16 flush u g H Hh) as REL.
  destruct (dispatch_h ivar_16 flush (u, g)) as [[] [u1 g1] | [u1 g1] | rc [u1 g1]];
    destruct (dispatch ivar_16 flush (whd u 0)) as [[] w2 | w2 | rc2 w2];
    cbn [amap InflateHmBridge.hrel fst InflHd2.ares_w InflHdS.hres_w] in REL, PB |- *; try contradiction;
    repeat match goal with
           | S : InflateHmBridge.srel _ _ |- _ => rewrite (InflHdLoop.srel_put _ _ S); exact PB
           | X : _ /\ _ |- _ => destruct X
           end.
Qed.

Section P17.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Hypothesis XCh : harm_EXTRA_coreAT.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation TOT0 := (ca_TOT0 v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation H := (ca_hd v).

  (** from +0x1fd8 with the record: mode := EXTRA, then EXTRA's record core, composed with the prefix *)
  Lemma exl_X_h : forall (w0 : iw) (M0 : word -> option byte) hb g0 g s1 c r1 n0 R M,
    Ck6aStmt.ck_tabs_shz0 M -> H <> 0 -> hctxA v RNG hb g0 -> ZiHdKept.hrel g0 g -> hrepA6 M H hb g ->
    CLRSA hb g0 g M ->
    gzh_name g = gzh_name g0 -> gzh_comment g = gzh_comment g0 -> (gzh_extra g = gzh_extra g0 \/ gzh_extra g = None) ->
    LMEMA v (mkW s1 c (irset_next r1 n0)) M -> cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    LXA v (mkW (iset_mode s1 EXTRA) c r1) -> LFIXA v R -> LVARSA v (mkW s1 c r1) R ->
    cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
    pinvc NI NO WN TOT0 (mkW (iset_mode s1 EXTRA) c r1) ->
    same_blocksA (w_s w0) s1 -> MFRAMEAH v hb g0 (ir_put (w_r w0)) (ir_put r1) M0 M -> 0 <= ir_put r1 <= NO ->
    0 <= ir_next r1 ->   (* HNE-2 A7: next past the pad *)
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw iex_D) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ harm_postA v w0 hb g0 M0 (harm_EXTRA (mkW (iset_head (iset_mode s1 EXTRA) H) c r1, g)) R' M' pc'.
  Proof using C FP XCh.
    intros w0 M0 hb g0 g s1 c r1 n0 R M T HH0 HC0 HK HR HCL Enm Ecm Ext HM C504 HX HF HV H1 PI SB MF Hput N4.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof F22 as F22'. rewrite ShadowSym.shadow_of_div in F22'. unfold SHB in F22'.
    pose proof (la_sh _ _ _ HM) as (Zs & _).
    pose proof (ia_fs v _ _ 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488.
    pose proof (la_map_S _ _ _ HM) as MS. unfold mapped in MS.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    assert (NI32 : 0 <= NI < 2 ^ 32) by lia. assert (NO32 : 0 <= NO < 2 ^ 32) by lia.
    destruct (iex_mode M R FA S F9 F7 F22' HFA HS HSa AmS Zs C488 ltac:(intros y Hy; apply MS; lia) RNG FpF FpS FpSs)
      as (R1 & MS1 & FR1).
    set (M1 := wbytes M (zw (S + 8)) (Z_to_le_bytes 4 16185)).
    pose proof (lmemA_upd_mode v (mkW s1 c (irset_next r1 n0)) M EXTRA C HM ltac:(cbn [w_r ir_put irset_next]; exact Hput))
      as HM1.
    cbn [wset_s w_s] in HM1.
    assert (HMn1 : LMEMAn v (mkW (iset_mode s1 EXTRA) c r1) M1).
    { split; [exists n0; exact HM1|]. unfold M1.
      apply cell_write_other; [exact C504 | lia | cbn; lia | lia | cbn; lia | cbn; lia]. }
    pose proof (ck_tabs_w v C M (S + 8) (Z_to_le_bytes 4 16185) T ltac:(lia) ltac:(cbn; lia)
                  ltac:(intros x Hx; cbn in Hx; right; right; right; lia)) as T1.
    assert (MFw : MFRAMEA v (ir_put r1) (ir_put r1) M M1)
      by (apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia]).
    pose proof (hctxA_hrel v RNG hb g0 g M HC0 HK HR) as HCg.
    pose proof (hrepA6_mframeA v C RNG hb g (ir_put r1) (ir_put r1) M M1 HCg HR ltac:(lia) ltac:(lia) MFw) as HR1.
    assert (HCL1 : CLRSA hb g0 g M1).
    { refine (CLRSA_step v C RNG hb g0 g g M M1 (ir_put r1) (ir_put r1) HC0 HK HR ltac:(lia) ltac:(lia)
                (MFRAMEAH_of v hb g _ _ M M1 MFw) HCL (CLRSA_noclr hb g g M1 (InflHdS.NOCLR_refl g)) _ _ _);
        intros N1 N2; exfalso; exact (N1 N2). }
    destruct (XCh v RNG (iset_mode s1 EXTRA) c r1 R1 M1 hb g T1 C FP HH0 HCg eq_refl HMn1 HX
                ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                ltac:(pose proof HV as (V21 & V24 & V26 & V19 & V30); cbn [w_r] in *; unfold LVARSA; cbn [w_r];
                      iaA_keepr; repeat split; assumption)
                ltac:(unfold M1; apply cell_write_other; [exact H1 | lia | cbn; lia | lia | cbn; lia | cbn; lia])
                PI ltac:(InflArmN6a.a7nb) HR1)
      as (R2 & M2 & pc2 & MS2 & POST).
    rewrite (dispatch_h_EXTRA' (ca_flush v) (iset_mode s1 EXTRA) c r1 g H eq_refl) in POST.
    exists R2, M2, pc2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
    pose proof (InflHdLoop.pinvc_head0 _ _ _ _ _ PI) as E0. cbn [w_s] in E0.
    assert (PB : ir_put (w_r (fst (InflHdS.hres_w (harm_EXTRA (mkW (iset_head (iset_mode s1 EXTRA) H) c r1, g))))) <= NO).
    { rewrite <- (dispatch_h_EXTRA' (ca_flush v) (iset_mode s1 EXTRA) c r1 g H eq_refl).
      apply (hres_put_le (ca_flush v) NI NO WN TOT0 _ g H NI32 NO32).
      - unfold whd. cbn [w_s]. destruct s1; reflexivity.
      - rewrite (InflHd2.whd_whd0 (mkW (iset_mode s1 EXTRA) c r1) H E0). exact PI. }
    apply (harm_postA_chain v C RNG w0 (mkW (iset_mode s1 EXTRA) c r1) hb g0 g M0 M1 _ R2 M2 pc2 HC0 HK HR1
             ltac:(cbn [w_r]; lia) PB
             ltac:(cbn [w_s]; eapply sbA_trans; [exact SB |]; unfold same_blocksA;
                   cbn [iset_mode is_self_blk is_window_blk is_wbits]; repeat split; reflexivity)
             ltac:(cbn [w_r]; eapply MFRAMEAH_trans; [exact MF | exact (MFRAMEAH_of v hb g _ _ M M1 MFw)
                                                    | intros x Hx; exact (hfpA6_hrel M (ca_hd v) hb g0 g HK HR x Hx)])
             HCL1 POST).
    - intros N1 _. destruct Ext as [Ext|Ext]; [exact Ext | exfalso; exact (N1 Ext)].
    - intros _ _. exact Enm.
    - intros _ _. exact Ecm.
  Qed.
End P17.
End FXG.
