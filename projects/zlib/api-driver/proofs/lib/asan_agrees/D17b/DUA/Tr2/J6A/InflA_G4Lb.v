(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_G4Lb.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate() G4 relational library, part 2 (       ,           ): the BAD exits. A BAD exit stores next to frame
   496, the message's address to strm->msg (ZP + 48) and BAD to state->mode, then breaks to the dispatch head.
   - lmemA_bad3: LMEMA for the BAD state from LMEMAN across the exit's three stores (the message store is
     InflMemS6a.lmemA_msg);
   - ia_head_entry0: InflHead6a.ia_head_entry (g-residue's) with MFRAMEA0 in place of MFRAMEA (its proof shows the
     head only writes frame 504), so that G4's HP_mf applies. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflDisp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Bad.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation WB := (ca_WB v). Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation WN := (ca_WN v). Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  (** a BAD exit's three stores (next to frame 496, the message, mode = BAD), from LMEMAN *)
  Lemma lmemA_bad3 : forall (w : iw) (M : word -> option byte) (m a : Z), LMEMAn v w M -> 0 <= ir_put (w_r w) <= NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A.MsgA.msgA_ok m a ->   (* r8 (g-residue): the message's string *)
    LMEMA v (wset_s (wset_c w (icset_msg (w_c w) m)) (iset_mode (w_s w) BAD))
      (wbytes (wbytes (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next (w_r w))))
                      (zw (ZP + 48)) (Z_to_le_bytes 8 a)) (zw (S + 8)) (Z_to_le_bytes 4 BAD)).
  Proof using C.
    intros w M m a HMn Hput OK.
    pose proof (lmemAn_next v w M C HMn Hput) as H1.
    pose proof (lmemA_msg v w _ m a C H1 Hput OK) as H2.
    exact (lmemA_upd_mode v (wset_c w (icset_msg (w_c w) m)) _ BAD C H2 Hput).
  Qed.

  (** InflHead6a.ia_head_entry with MFRAMEA0 *)
  Lemma ia_head_entry0 : forall (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    IAFP v RNG -> LMEMA v w M -> LXA v w -> LFIXA v R ->
    getr R 27 = zw (ir_have (w_r w)) -> getr R 20 = zw (ir_hold (w_r w)) -> getr R 19 = zw (ir_bits (w_r w)) ->
    getr R 29 = zw (ir_left (w_r w)) ->
    HEAD <= is_mode (w_s w) <= MEM -> 0 <= ir_put (w_r w) <= NO -> 0 <= ir_next (w_r w) <= NI ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw pca_disp) M s6a_rom)
                    (mkst R' (zw (pca_arm (is_mode (w_s w)))) M' s6a_rom)
      /\ ENTRYA v w R' M' /\ MFRAMEA0 v (ir_put (w_r w)) (ir_put (w_r w)) M M'.
  Proof using C.
    intros RNG w R M FP HM HX HF H24 H26 H19 H30 Hmd Hput Hnx.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_am v C) as (_ & _ & _ & _ & Am_S & _).
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof (la_sh _ _ _ HM) as (ZS & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
    pose proof (shz0_cell s6a_segs M S 7176 (S + 8) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Csh.
    pose proof (isl_mode s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)) as Cm.
    cbn [iset_head is_mode] in Cm.
    pose proof (ia_fs v w M 440 _ HM ltac:(unfold ia_fslots; ia_inl)) as C464.   (* 1.4: -HEAD at frame 440 *)
    pose proof (ia_fpS v RNG FP) as Rs. pose proof (ia_fpSs v RNG FP C) as Rsh.
    assert (Rf : rng RNG FA 512) by (apply (rng_sub RNG FA 640); [exact (ia_fpF v RNG FP C) | lia | lia]).
    pose proof (ia_lay v C) as (_ & _ & _ & _ & _ & _ & DS & _).
    destruct (ia_disp RNG (is_mode (w_s w)) R M FA S (I0 + ir_next (w_r w)) ltac:(unfold ia_tmode; lia) (la_rod _ _ _ HM)
                F9 F7 F22 F31 F28 ltac:(lia) Fa2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Csh Cm C464
                (la_nextc _ _ _ HM) ltac:(intros x Hx; apply (la_map_f _ _ _ HM); lia)
                ltac:(intros x Hx; apply (la_map_f _ _ _ HM); lia) Rf Rs Rsh (fa_img _ _ FP))
      as (R' & MS & R'21 & R'27 & R'1 & FR).
    (* zlib 1.4 (                 , as InflHead6a): the dispatch stores frame 504 and then frame 488 *)
    set (M1 := wbytes M (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 56) / 2 ^ 3))).
    set (M' := wbytes M1 (zw (FA + 488)) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3))).
    destruct (ia_rd_tmp2 v C 504 488 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (DJ & DJs).
    assert (HA : agree_out [(FA + 504, 8); (FA + 488, 8)] M M').
    { unfold M', M1. apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes'; lia |].
      - apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; lia |].
        intros x Hx. rewrite length_Z_to_le_bytes' in Hx. cbn [in_franges]. lia.
      - intros x Hx. rewrite length_Z_to_le_bytes' in Hx. cbn [in_franges]. lia. }
    assert (HG : forall x : word, M x <> None -> M' x <> None)
      by (intros x Hx; unfold M', M1; apply wbytes_grows; apply wbytes_grows; exact Hx).
    assert (HM' : LMEMA v w M').
    { apply (lmemA_agree v w M M' [(FA + 504, 8); (FA + 488, 8)] C HM HA HG); [| exact DJ | | exact Hput].
      - unfold M', M1. apply mem_inv_wbytes; [| lia | rewrite length_Z_to_le_bytes'; lia |].
        + apply mem_inv_wbytes; [exact (la_inv _ _ _ HM) | lia | rewrite length_Z_to_le_bytes'; lia |].
          intros x Hx. rewrite length_Z_to_le_bytes' in Hx. apply (la_map_f _ _ _ HM). lia.
        + intros x Hx. rewrite length_Z_to_le_bytes' in Hx. apply wbytes_grows. apply (la_map_f _ _ _ HM). lia.
      - exact (stk_shz0_agree s6a_segs _ M M' CSP IA_CSTK HA DJs Stk). }
    exists R', M'. split; [exact MS|].
    split.
    - split; [exact HM'|]. split; [exact HX|].
      split.
      + split.
        * unfold LFIXA. rewrite !FR by reflexivity. exact HF.
        * split; [|split; [exact R'27 | exact R'1]].
          unfold LVARSA. cbv zeta. split; [exact R'21|].
          rewrite !FR by reflexivity. split; [exact H24|]. split; [exact H26|]. split; [exact H19 | exact H30].
      + split.
        * unfold M'. rewrite Z.shiftr_div_pow2 by lia. apply cell_write_same; lia.
        * unfold M', M1. rewrite Z.shiftr_div_pow2 by lia.
          apply cell_write_other; [apply cell_write_same; lia | lia | lia | lia | rewrite length_Z_to_le_bytes'; lia
                                  | rewrite length_Z_to_le_bytes'; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
    - split; [lia|]. split; [exact HG|].
      intros x X1 _ _ _ _ _ _. unfold M', M1.
      rewrite wbytes_inside; [| lia | rewrite length_Z_to_le_bytes'; lia |].
      + rewrite wbytes_inside; [reflexivity | lia | rewrite length_Z_to_le_bytes'; lia |].
        rewrite length_Z_to_le_bytes'. cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
      + rewrite length_Z_to_le_bytes'. cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
  Qed.
End Bad.
End FXG.
