(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver world, the hard NU chain: HNE-2 A7's NU forms out. len_armA_L / len__armA_L / len_armA / len__armA keep the lead's statements; len_armA_L7 / len__armA_L7 (arm_stmtA_L7, InflA_LenWa edition 3) are new; len_coreA takes           's 1.4 LFIXA7 and slot 488 *)
(*                    driver (unpadded) world, second mechanical pass: 0 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped; ivar_ref -> ivar_16 (8) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LenA6a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5 (g-residue,           ): the LEN and LEN_ arm statements (InflA_LenWa.arm_stmtA_L, hence
   InflCtx6a.arm_stmtA), the twins of J6U/InflA_Len7's arm_LEN_sim / arm_LEN__sim:
   - LEN: InflA_LenA5a.len_slowAK (have < 6 or left < 258) or InflA_LenF6a.len_fastA, against arm_LEN;
   - LEN_: InflA_LenUa.ialenU (mode := LEN) into LEN's, against arm_LEN_ = set_mode LEN ;; arm_LEN.
   Premises: the distance half's two statements (InflA_LenXa.lenext_nzA / lenext_ztailA) and        's normal-mode
   inflate_fast contract (J6AF/IfSpecF.inflate_fast_spec6aF, proved by J6AF/IffspecF.inflate_fast_spec6aF_ok). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflCtx6 InflArmLib6 InflA_LenF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF Require Import IfSpecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflOpen6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenXa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenUa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenA3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenA5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenF6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Arms.
  Hypothesis LNZ : lenext_nzA.
  Hypothesis LZT : lenext_ztailA.
  Hypothesis IFF : forall RNG, inflate_fast_spec6aF RNG.

  (** LEN's arm from LEN's entry, slow or fast *)
  Lemma len_coreA : forall v RNG s c r R M, ictxA v -> IAFP v RNG ->
    is_mode s = LEN -> pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) (mkW s c r) ->
    LMEMA v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA7 v R -> LVARSA v (mkW s c r) R ->
    cell s6a_segs M (fa_ofA (ca_sp v) + 488) 8 (Z.shiftr (ca_S v + 108) 3) ->   (*             the 1.4 slot *)
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pca_arm LEN)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M (arm_LEN ivar_16 (mkW s c r)) R' M' pc'
      /\ res_frameN v (mkW s c r) M (arm_LEN ivar_16 (mkW s c r)) M'.
  Proof using LNZ LZT IFF.
    intros v RNG s c r R M C FP Hm HP HM HX HF HV C504.
    (*                  , driver world: next's lower bound is pinvc's (my world took it from HNE-2 A7's NU record) *)
    assert (N4 : 0 <= ir_next r).
    { pose proof HP as HP0. InflArmLib6.open_pinv HP0. InflArmLib6.open_rinv RI. cbn [w_r] in Rnx0. exact Rnx0. }
    (*            1.4: the fast path also needs bits < 8 *)
    destruct (Z_lt_le_dec (ir_have r) 6) as [Hh|Hh];
      [| destruct (Z_lt_le_dec (ir_left r) 258) as [Hl|Hl];
         [| destruct (Z_lt_le_dec (ir_bits r) 8) as [Hb|Hb]]].
    - exact (len_slowAK LNZ LZT v RNG C FP s c r R M Hm (or_introl Hh) HP HM HX HF HV C504 N4).
    - exact (len_slowAK LNZ LZT v RNG C FP s c r R M Hm (or_intror (or_introl Hl)) HP HM HX HF HV C504 N4).
    - exact (len_fastA v C RNG FP (IFF RNG) s c r R M Hm Hh Hl Hb HP HM HX HF HV).
    - exact (len_slowAK LNZ LZT v RNG C FP s c r R M Hm (or_intror (or_intror Hb)) HP HM HX HF HV C504 N4).
  Qed.

  (*                      , zlib 1.4: from ENTRYA_L7 (no t2); len_armA_L below is its weakening *)
  Theorem len_armA_L7 : arm_stmtA_L7 LEN.
  Proof using LNZ LZT IFF.
    intros v RNG w R M C FP Hm HE HP. destruct w as [s c r]. cbn [w_s] in Hm.
    rewrite InflArmLib6.dispatch_eq. cbn [w_s]. rewrite Hm.
    change (InflArmLib6.arm_for ivar_16 (ca_flush v) LEN) with (arm_LEN ivar_16).
    destruct HE as (HM & HX & HF & HV & C504).
    exact (len_coreA v RNG s c r R M C FP Hm HP HM HX HF HV C504).
  Qed.

  Theorem len_armA_L : arm_stmtA_L LEN.
  Proof using LNZ LZT IFF. exact (arm_stmtA_L_of_L7 LEN len_armA_L7). Qed.

  Theorem len_armA : arm_stmtA LEN.
  Proof using LNZ LZT IFF. exact (arm_stmtA_of_L LEN len_armA_L). Qed.

  Local Ltac mfw := apply MFRAMEAN_w; [lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia |
                    let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy; rewrite ?length_Z_to_le_bytes in Hy;
                    cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy; lia].

  Lemma arm_LEN__eq : forall s c r, arm_LEN_ ivar_16 (mkW s c r) = arm_LEN ivar_16 (mkW (iset_mode s LEN) c r).
  Proof. intros s c r. reflexivity. Qed.

  (** LEN_: mode := LEN, then LEN's arm *)
  (*                      , zlib 1.4: from ENTRYA_L7 (no t2: CODELENS's DISTS-built path does not reload it) *)
  Theorem len__armA_L7 : arm_stmtA_L7 LEN_.
  Proof using LNZ LZT IFF.
    intros v RNG w R M C FP Hm HE HP. destruct w as [s c r]. cbn [w_s] in Hm.
    rewrite InflArmLib6.dispatch_eq. cbn [w_s]. rewrite Hm.
    change (InflArmLib6.arm_for ivar_16 (ca_flush v) LEN_) with (arm_LEN_ ivar_16).
    rewrite arm_LEN__eq.
    destruct HE as (HM & HX & HF & HV & C504).
    pose proof (ia_open v RNG _ M C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] [Z0 Z1] DSF DZF DZS AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F3 & F4 & F10).
    pose proof HP as HP0. InflArmLib6.open_pinv HP0. InflArmLib6.open_rinv RI. clear PS PX PB PC WI CR SR CI.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    assert (Hput : 0 <= ir_put r <= ca_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    destruct (ialenU M R (fa_ofA (ca_sp v)) (ca_S v) RNG F9 ltac:(rewrite F22, shadow_of_div; reflexivity) F7
                ltac:(lia) ltac:(lia) DSF AmF AmS ZS
                ltac:(apply FS; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right]))
                ltac:(intros x Hx; apply WW; right; left; lia) Rf Rs Rsh)
      as (R1 & Ms1 & Pf1).
    unfold lenU_mem in Ms1. replace (BAD + -9) with LEN in Ms1 by (unfold LEN, BAD; reflexivity).
    set (M1 := wbytes M (zw (ca_S v + 8)) (Z_to_le_bytes 4 LEN)) in *.
    pose proof (lmemA_upd_mode v (mkW s c r) M LEN C HM ltac:(cbn [w_r]; exact Hput)) as HM1.
    cbn [wset_s w_s w_c w_r] in HM1. fold M1 in HM1.
    assert (HX1 : LXA v (mkW (iset_mode s LEN) c r)).
    { apply LXA_U. pose proof (proj1 (LXA_U v _) HX) as HXu. InflArmLib6.open_lx HXu.
      apply (InflArmLib6.LX_step0 (iaU v) s c r _ c r HXu); cbn [is_mode iset_mode is_wrap is_wbits is_flags is_havedict
                                                                   is_back]; try reflexivity; rewrite ?Hm.
      all: first [ reflexivity | exact Xret | exact Xmsg | unfold LEN_, HEAD; discriminate | unfold LEN_, BAD; discriminate
                 | unfold InflCtx6.live_mode, LEN, SYNC; discriminate
                 | unfold InflCtx6.bk_ok, LEN, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
    assert (HF1 : LFIXA7 v R1).
    { unfold LFIXA7. rewrite !Pf1 by reflexivity. exact HF. }
    assert (HV1 : LVARSA v (mkW (iset_mode s LEN) c r) R1).
    { unfold LVARSA. cbn [w_r]. rewrite !Pf1 by reflexivity. exact HV. }
    assert (C504' : cell s6a_segs M1 (fa_ofA (ca_sp v) + 488) 8 (Z.shiftr (ca_S v + 108) 3)).
    { subst M1. apply cell_write_other; [exact C504 | lia | lia | lia | rewrite length_Z_to_le_bytes; lia
                                        | rewrite length_Z_to_le_bytes; lia]. }
    destruct (len_coreA v RNG (iset_mode s LEN) c r R1 M1 C FP ltac:(reflexivity)
                (InflA_LenF.pinv_LEN__LEN _ _ _ _ s c r HP Hm) HM1 HX1 HF1 HV1 C504')
      as (R' & M' & pc' & Ms2 & HPo & HFN).
    assert (SB : same_blocksA (w_s (mkW s c r)) (w_s (mkW (iset_mode s LEN) c r)))
      by (cbn [w_s]; split; [reflexivity | split; reflexivity]).
    assert (MF1 : MFRAMEAN v (ir_put (w_r (mkW s c r))) (ir_put (w_r (mkW (iset_mode s LEN) c r))) M M1)
      by (cbn [w_r]; subst M1; mfw).
    exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
    split; [exact (arm_postA_chain v (mkW s c r) (mkW (iset_mode s LEN) c r) M M1 _ R' M' pc' HPo SB
                     (MFRAMEAN_of v _ _ _ _ MF1))
           | exact (res_frameN_chain v (mkW s c r) (mkW (iset_mode s LEN) c r) M M1 _ M' HFN MF1)].
  Qed.

  Theorem len__armA_L : arm_stmtA_L LEN_.
  Proof using LNZ LZT IFF. exact (arm_stmtA_L_of_L7 LEN_ len__armA_L7). Qed.

  Theorem len__armA : arm_stmtA LEN_.
  Proof using LNZ LZT IFF. exact (arm_stmtA_of_L LEN_ len__armA_L). Qed.
End Arms.
End FXG.
