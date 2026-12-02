(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_fr_lib PA_minv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtDU ZdStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import deflateGetDictionary_siteOSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
 
Local Ltac zlen7 := cbv beta delta [ZIface.zlength Prelim.zlength] in *.

 
 
 
Lemma CB2_merge7SU : forall m A n1 n2 bs1 bs2 N, rw_cells psegsUS m A [CB n1 bs1; CB n2 bs2] -> (n1 + n2)%nat = N ->
  exists bs, rw_cells psegsUS m A [CB N bs].
Proof.
  intros m A n1 n2 bs1 bs2 N H E. pose proof (rw_cells_merge psegsUS m A [] [CB n1 bs1; CB n2 bs2] [] H) as X.
  cbn [app cells_size csize] in X. rewrite Nat.add_0_r in X. rewrite E in X. eexists; exact X.
Qed.

Lemma rw_cells_CB_bytes7SU : forall m A n bs, rw_cells psegsUS m A [CB n bs] -> bytes_at psegsUS m A bs.
Proof. intros m A n bs [[_ B] _]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B. Qed.

Lemma blk_ivls_forall7SU : forall L ids (P : Z * Z -> Prop),
  (forall b blk, In b ids -> L b = Some blk -> P (blk_addr blk, blk_addr blk + blk_size blk)) -> Forall P (ZdStmt2DU.blk_ivls L ids).
Proof.
  intros L ids P. unfold ZdStmt2DU.blk_ivls. induction ids as [|b ids IH]; intros H; cbn [flat_map]; [constructor|].
  apply Forall_app. split.
  - destruct (L b) as [blk|] eqn:E; [constructor; [eapply H; [left; reflexivity| exact E]| constructor]| constructor].
  - apply IH. intros b' blk' Hb' E'. eapply H; [right; exact Hb'| exact E'].
Qed.

Lemma rw_cells_C8_eqOSU : forall m A (x y : word), rw_cells psegsUS m A [C8 x] -> rw_cells psegsUS m A [C8 y] -> x = y.
Proof.
  intros m A x y R1 R2.
  pose proof (rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1). pose proof (rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
  cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
  assert (E : le8 x = le8 y).
  { apply List.nth_error_ext. intros i. pose proof (length_le8 x) as Lx. pose proof (length_le8 y) as Ly.
    destruct (Nat.lt_ge_cases i 8) as [LT|GE].
    - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
    - rewrite !(proj2 (nth_error_None _ _)) by lia. reflexivity. }
  rewrite <- (le_bytes_to_word_le8 x), <- (le_bytes_to_word_le8 y), E. reflexivity.
Qed.

 
Lemma stk_rebuild1SU : forall W m m' lo sp pc hi cp,
  stk psegsUS m sp hi -> munch W m m' -> wmono psegsUS m m' ->
  stk psegsUS m' lo sp -> rw_cells psegsUS m' pc [C4 cp] ->
  disjoint_from W sp (pc - sp) -> disjoint_from W (pc + 4) (hi - (pc + 4)) ->
  lo <= sp -> sp <= pc -> pc + 4 <= hi -> stk psegsUS m' lo hi.
Proof.
  intros W m m' lo sp pc hi cp SH MU WM SL PC D1 D2 H1 H2 H3.
  destruct (stk_split psegsUS m sp pc hi SH ltac:(lia)) as [G1 R1].
  destruct (stk_split psegsUS m pc (pc + 4) hi R1 ltac:(lia)) as [_ G3].
  assert (G1' : stk psegsUS m' sp pc) by (eapply stk_transport_disjoint; [exact G1| exact MU| exact WM| exact D1]).
  assert (G3' : stk psegsUS m' (pc + 4) hi) by (eapply stk_transport_disjoint; [exact G3| exact MU| exact WM| exact D2]).
  assert (G2 : stk psegsUS m' pc (pc + 4)) by exact (stk_of_rw_cells psegsUS m' pc [C4 cp] PC).
  eapply stk_merge; [exact SL| | lia].
  eapply stk_merge; [exact G1'| | lia].
  eapply stk_merge; [exact G2| exact G3'| lia].
Qed.

Section DgdSiteProofSU.
  Context {rc : runConstT}.
   
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, LibRepP.fp_strm pv a \/ LibRepP.fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, LibRepP.fp_strm pv a \/ LibRepP.fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> LibRepP.ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis trep_arena : forall m t LA HA blk, trep m t LA HA -> (3 <= length LA)%nat ->
      trep m t (blk :: LA) HA /\ (forall a, tfp t (blk :: LA) HA a -> tfp t LA HA a).
  Hypothesis trep_cells : forall m t LA HA, trep m t LA HA -> exists cs, cells_size cs = 48%nat /\ rw_cells psegsUS m (PDSL_STATICS + 40) cs.
  Hypothesis trep_begin : forall m t (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z),
      DslZlibS.zt_ihdr t = 0 -> DslZlibS.zt_heads t = [] -> DslZlibS.zt_ibufs t = [] -> DslZlibS.zt_win t = arr_make (Z.of_N SC_WIN) 0 ->
      rw_cells psegsUS m (PDSL_STATICS + 40) [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
      rw_cells psegsUS m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
      trep m t [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] (fun _ => None).
  Hypothesis trep_t : forall m t t' LA HA, trep m t LA HA -> DslZlibS.zt_win t' = DslZlibS.zt_win t -> DslZlibS.zt_ihdr t' = DslZlibS.zt_ihdr t ->
      DslZlibS.zt_heads t' = DslZlibS.zt_heads t -> DslZlibS.zt_ibufs t' = DslZlibS.zt_ibufs t -> trep m t' LA HA.
  Hypothesis srep_def_mono : forall m L HA HA' pv z ds, srep_def m L HA pv z ds -> (forall a h, HA a = Some h -> HA' a = Some h) ->
      srep_def m L HA' pv z ds.
  Hypothesis srep_inf_mono : forall m L HA HA' pv z st, srep_inf m L HA pv z st -> (forall a h, HA a = Some h -> HA' a = Some h) ->
      srep_inf m L HA' pv z st.
   
  Hypothesis ZD2 : ZdStmt2DU.zd_lib2DU srep_def trep.
  #[local] Abbreviation LIB := (LibRepP.librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (LibRepP.librepPx srep_def srep_inf trep tfp).

   
  Lemma LR_FRAME_LIBSU : LR_FRAME_lawSU LIB.
  Proof. intros m m' d ps LA LBL H1 H2 H3. eapply LibRepP.lr_frame_ok; eassumption. Qed.
  Lemma LR_VM_LIBSU : LR_VM_lawSU LIB.
  Proof. intros m d d' ps LA LBL H1 H2 H3 H4 H5. eapply LibRepP.lr_vm_ok; eassumption. Qed.

   
  Lemma def_slot_low7SU : forall F (d : DS) st m c LA LBL HA slot z ds hn pv,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> LIBX m d (pws c) LA LBL HA -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} -> nthN slot (pws c) 0 = pv ->
    srep_def m (LibRepP.bmap (d_blocks d) LBL) HA pv z ds
    /\ (forall a, LibRepP.fp_strm pv a \/ LibRepP.fp_blks (LibRepP.bmap (d_blocks d) LBL) (def_blks ds) a ->
          0 <= a < ATOP /\ (a < AddrUS.img_lo \/ AddrUS.img_hi <= a))
    /\ Forall (fun iv : Z * Z => 0 <= fst iv /\ snd iv <= ATOP /\ (snd iv <= AddrUS.img_lo \/ AddrUS.img_hi <= fst iv))
              (ZdStmt2DU.strm_ivls (LibRepP.bmap (d_blocks d) LBL) pv ds)
    /\ (exists sblk, In sblk (lib_arena LA) /\ pv = blk_addr sblk + 16 /\ 16 + 112 <= blk_size sblk).
  Proof.
    intros F d st m c LA LBL HA slot z ds hn pv HP LRX SLT NTH PWSL.
    pose proof (LibRepP.lux_slot_rep LRX) as SL.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof (SL (N.to_nat slot) SLT') as SR. unfold LibRepP.slot_rep in SR.
    rewrite nthN_nth in NTH. rewrite nthN_nth in PWSL. rewrite NTH, PWSL in SR. cbn [h_kind h_p] in SR.
    destruct SR as (_ & _ & ILA & SREP).
    destruct ILA as (sblk & INsblk & EPV & SBSZ). change (Z.of_N SIZEOF_z_stream) with 112 in SBSZ.
    assert (INsblkL : In sblk (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact (LibRepP.pay_arena_sub _ _ INsblk)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INsblkL) as (SB1 & SB2 & SB3 & SB4 & SB5).
    split; [exact SREP|]. split; [| split].
    - intros a [Ha|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      + unfold LibRepP.fp_strm in Ha. change (Z.of_N SIZEOF_z_stream) with 112 in Ha. clear -Ha EPV SBSZ SB1 SB3 SB4 SB5. lia.
      + assert (IN0 : In blk0 (ac_lb F ++ LA ++ LBL))
          by (apply in_or_app; right; apply in_or_app; right; eapply LibRepP.bmap_In; exact Hblk0).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN0) as (R1 & _ & R3 & R4 & R5). clear -R0 R1 R3 R4 R5. lia.
    - unfold ZdStmt2DU.strm_ivls. constructor.
      + cbn [fst snd]. unfold ZdStmtDU.ZSTRM_SIZE. clear -EPV SBSZ SB1 SB3 SB4 SB5. lia.
      + apply blk_ivls_forall7SU. intros b blk Hb E.
        assert (IN0 : In blk (ac_lb F ++ LA ++ LBL))
          by (apply in_or_app; right; apply in_or_app; right; eapply LibRepP.bmap_In; exact E).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN0) as (R1 & _ & R3 & R4 & R5). cbn [fst snd]. clear -R1 R3 R4 R5. lia.
    - exists sblk. split; [exact (LibRepP.pay_arena_sub _ _ INsblk)| split; [exact EPV| exact SBSZ]].
  Qed.

  

  Lemma presSU_dgdSU : forall F st LA LBL m m' W S pdl,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> suactx_ok F -> munch W m m' -> wmono psegsUS m m' -> ac_lo F <= pdl ->
    Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F - SU_DS_FRAME) \/ (pdl <= fst iv /\ snd iv <= pdl + 4) \/ In iv S) W ->
    scr_ivs LA S -> presSU F (fun a => pdl <= a < pdl + 4) m m'.
  Proof.
    intros F st LA LBL m m' W S pdl HP AOK MU WM PLO FW SI a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *.
    pose proof (scr_facts_of st (ac_lb F) LA LBL S m HP SI) as SF.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F - 352 <= x /\ ~ (pdl <= x < pdl + 4))) ->
                  (forall iv, In iv S -> ~ (fst iv <= x < snd iv)) -> outside W x).
    { intros x H1 H4. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. destruct F1 as [F1|[F1|F1]]; try lia. pose proof (H4 _ F1). cbn in *. lia. }
    unfold pclientSU, plib_wSU, GLOBALS_TOP, PRELRO_LO, PLIB_W_LO, PLIB_W_HI, SU_DS_FRAME in HC. cbv beta in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply OUT; [lia|]. intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). lia.
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
      apply OUT; [lia|]. intros iv Hiv.
      destruct (sf_blk _ _ _ SF iv b Hiv HbL (lb_not_tail st (ac_lb F) LA LBL m b HP Hb)); lia.
    - apply OUT; [lia|]. intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). lia.
  Qed.

  Theorem deflateGetDictionary_siteO_r2_proofSU : deflateGetDictionary_siteOSU_stmt LIB LibRepP.hpP.
  Proof.
    unfold deflateGetDictionary_siteOSU_stmt.
    intros F d st m c slot z ds hnv sdict sp pdl frame jl
           x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK MC SLT NTH W13 SDC SDR FRC FRB SP16 SPD DEP DLW FRP PDL4 PDLT X1E FRM.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & C6B & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23).
    destruct LR as [HA LRX].
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME, DGD_DEPTH_SU in *.
     
    assert (GE : ds_strstart ds + ds_lookahead ds <= ds_high_water ds)
      by (pose proof W13 as X; unfold dslp_win13 in X; apply Z.ltb_ge in X; exact X).
     
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_; _] _) SCC) as [_ SCC34]. cbn [cells_size csize Nat.add] in SCC34.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC34) as [SD24 _]. cbn [cells_size csize Nat.add] in SD24.
    replace (PDSL_STATICS + 8 + Z.of_nat 16) with (PDSL_STATICS + 24) in SD24 by lia.
    clear SCC34.
    assert (IN3L : In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN3L) as (Z1 & Z2 & Z3 & Z4 & Z5). cbn in Z1, Z2, Z3, Z4, Z5.
    assert (A3E : sdict = A3 + 16).
    { pose proof (rw_cells_C8_eqOSU _ _ _ _ SDC SD24) as EA3. apply (f_equal bv_unsigned) in EA3.
      rewrite !unsigned_lit in EA3 by (clear - SDR Z1 Z4 AH; lia). exact EA3. }
    subst sdict. clear SD24.
     
    destruct (def_slot_low7SU F d st m c LA LBL HA slot z ds hnv (nthN slot (pws c) 0) HP LRX SLT NTH eq_refl)
      as (SREP & FPA & SIV & (sblk & INsblk & EPV & SBSZ)).
    assert (INsblkL : In sblk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact INsblk).
     
    set (S := [(A3 + 16, A3 + 16 + 32768)]).
    assert (TL3 : In (p3, A3, 32784) (scr_tail LA)).
    { (unfold scr_tail; rewrite ELA, length_app; cbn [length]; replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia;
      rewrite skipn_app, skipn_all2 by lia; replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia; cbn; tauto). }
    assert (SI3 : scr_ivs LA S).
    { intros iv [<-|[]]. exists (p3, A3, 32784). (split; [exact TL3| cbn; lia]). }
    pose proof (scr_facts_of st (ac_lb F) LA LBL S m HP SI3) as SF3.
    assert (DSB : A3 + 16 + 32768 <= blk_addr sblk \/ blk_addr sblk + blk_size sblk <= A3 + 16).
    { exact (sf_blk _ _ _ SF3 (A3 + 16, A3 + 16 + 32768) sblk (or_introl eq_refl) INsblkL (lib_arena_not_tail st (ac_lb F) LA LBL m sblk HP INsblk)). }
     
    destruct (stk_split psegsUS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)) as [STlo SThi].
    unfold wz, SU_DEFLATEGETDICTIONARY in *.
     
    pose proof (ZdStmt2DU.zd2_getdict _ _ ZD2) as GD.
    eapply evt_cut.
    { eapply (GD (LibRepP.bmap (d_blocks d) LBL) HA m FR fc) with (lo := ac_lo F) (dcap := 32768) (jl := jl) (junk := j3);
        [ exact SREP
        | unfold ZdStmt2DU.zd_pre, ZdStmtDU.ZD_STACK_U; rewrite !unsigned_lit by (clear -ALO CE DEP SPD AL AH AAB AB47; lia);
          split; [exact MEMI|]; split; [exact STlo|]; split; [clear - DEP; lia|]; split; [exact SP16|]; split; [exact X1E| exact FRM]
        | unfold ZdStmt2DU.stk_apart; rewrite unsigned_lit by (clear -ALO CE DEP SPD AL AH AAB AB47; lia);
          eapply Forall_impl; [| exact SIV]; intros [l h] (H1 & H2 & _); cbn [fst snd] in *; right; clear - H2 CE; lia
        | exact J3
        | lia
        | clear - Z1; lia
        | exact DLW
        | exact PDL4
        | right; clear - Z4 CE; lia
        | rewrite unsigned_lit by (clear -ALO CE DEP SPD AL AH AAB AB47; lia); lia
        | intros a Ha; split; intros X;
            [ destruct Ha as [Ha|Ha];
              [ unfold LibRepP.fp_strm in X; change (Z.of_N SIZEOF_z_stream) with 112 in X; rewrite EPV in X; clear - X Ha DSB SBSZ; lia
              | destruct (FPA a (or_introl X)) as [R _]; clear - R Ha CE DEP FRP; lia ]
            | destruct Ha as [Ha|Ha];
              [ destruct X as (b0 & blk0 & Hb0 & Hblk0 & R0);
                pose proof (LibRepP.bmap_In _ _ _ _ Hblk0) as IB;
                assert (IBL : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact IB);
                destruct (sf_blk _ _ _ SF3 (A3 + 16, A3 + 16 + 32768) blk0 (or_introl eq_refl) IBL (lbl_not_tail st (ac_lb F) LA LBL m blk0 HP IB)) as [Y|Y];
                  cbn [fst snd] in Y; clear - Y R0 Ha; lia
              | destruct (FPA a (or_intror X)) as [R _]; clear - R Ha CE DEP FRP; lia ] ]
        | right; clear - Z4 CE DEP FRP; lia
        | exact GE ]. }
    cbv beta. intros ms5 PO5.
    destruct (deflateGetDictionary_m ds) as [rcv dd] eqn:EGD.
    destruct PO5 as (u0 & u1 & u2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & u3 & u4 & u5 & u6 & fc5 & m5 & -> & FRM5 & RCR & MU5 & WM5 & MEMI5 & ST5
                     & SREP5 & DLC5 & DDL & DDB & junk' & DP5).
    apply evt_done.
    rewrite unsigned_lit in ST5, MU5 by (clear -ALO CE DEP SPD AL AH AAB AB47; lia). cbn [app] in MU5.
    assert (DLR : 0 <= zlength dd <= 32768) by (clear - DDL; zlen7; lia).
    set (W5 := [(A3 + 16, A3 + 16 + 32768); (pdl, pdl + 4); (ac_lo F, sp)]) in MU5.
     
    assert (DICTB5 : bytes_at psegsUS m5 (A3 + 16) (to_bytes dd)).
    { apply (rw_cells_CB_bytes7SU m5 (A3 + 16) (length dd)). exact (proj1 (proj1 (rw_cells_app psegsUS m5 _ [_] [_]) DP5)). }
    destruct (CB2_merge7SU m5 (A3 + 16) _ _ _ _ 32768 DP5) as (j3n & DICT5').
    { apply Nat2Z.inj. rewrite Nat2Z.inj_add, Z2Nat.id by (unfold zlength in *; lia).
      assert (E32 : Z.of_nat 32768 = 32768) by (vm_compute; reflexivity). rewrite E32. unfold zlength in *. lia. }
    clear DP5.
     
    assert (ST2 : stk psegsUS m5 (ac_lo F) (ac_sp F)).
    { eapply (stk_rebuild1SU W5 m m5 (ac_lo F) sp pdl (ac_sp F)); [exact SThi| exact MU5| exact WM5| exact ST5| exact DLC5| | | lia| lia| lia];
        subst W5; cbn [disjoint_from]; clear - Z4 CE DEP FRP PDLT; repeat split; lia. }
    assert (V5 : VAT psegsUS m5 (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU5| exact WM5|].
      subst W5. cbn [disjoint_from]. unfold SU_V_OFF. clear - Z4 CE DEP FRP PDLT SPD. repeat split; lia. }
    assert (FRC5 : rw_cells psegsUS m5 sp frame).
    { eapply rw_cells_transport; [exact FRC| exact MU5| exact WM5|]. subst W5. cbn [disjoint_from]. clear - Z4 CE DEP FRP. repeat split; lia. }
     
    assert (WA5 : warm W5 (ac_lo F) (ac_sp F + SU_V_OFF + 648) S).
    { subst W5. unfold SU_V_OFF. apply warm_cons_scr; [left; reflexivity|]. apply warm_cons_stk; [lia| lia|]. apply warm_cons_stk; [lia| lia|]. apply warm_nil. }
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (B1 & B2 & B3 & B4 & B5). cbn in B1, B2, B3, B4, B5.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN2L) as (G1 & G2 & G3 & G4 & G5). cbn in G1, G2, G3, G4, G5.
    pose proof (scr_last_sep st (ac_lb F) LA LBL LA0 m _ _ _ _ _ HP ELA ltac:(apply in_or_app; right; right; left; reflexivity)) as D13. cbn in D13.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (NE32 : blk_id (p3, A3, 32784) <> blk_id (p2, A2, 16400)).
    { rewrite ELA in ND. replace (LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)])
        with ((LA0 ++ [(p4, A4, 32784); (p3, A3, 32784)]) ++ [(p2, A2, 16400); (p1, A1, 8208)]) in ND by (rewrite <- app_assoc; reflexivity).
      rewrite !map_app in ND. pose proof (nodup_mid _ _ _ _ ND) as ND2. rewrite <- !map_app in ND2.
      exact (nodup_map_split blk_id _ _ _ _ ND2 ltac:(apply in_or_app; right; right; left; reflexivity) (or_introl eq_refl)). }
    pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP IN3L IN2L NE32) as D23. cbn in D23.
    clear ND.
    assert (J15 : rw_cells psegsUS m5 (A1 + 16) [CB 8192 j1]).
    { eapply rw_cells_transport; [exact J1| exact MU5| exact WM5|]. change (Z.of_nat (cells_size [CB 8192 j1])) with 8192.
      subst W5. cbn [disjoint_from]. clear - D13 B4 Z4 CE DEP FRP. repeat split; lia. }
    assert (J25 : rw_cells psegsUS m5 (A2 + 16) [CB 16384 j2]).
    { eapply rw_cells_transport; [exact J2| exact MU5| exact WM5|]. change (Z.of_nat (cells_size [CB 16384 j2])) with 16384.
      subst W5. cbn [disjoint_from]. clear - D23 G4 Z4 CE DEP FRP. repeat split; lia. }
    assert (SCC5 : rw_cells psegsUS m5 (PDSL_STATICS + 8)
                     [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]).
    { eapply statics_ptrs_frame_arm; first [exact WA5| exact HP| exact SI3| exact CE| exact MU5| exact WM5| exact SCC| (cbn; lia)]. }
    assert (SCR5 : scratch_ok m5 d LA).
    { split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3n.
      split; [exact ELA|]. split; [exact SCC5|]. split; [exact J15|]. split; [exact J25|]. exact DICT5'. }
     
    assert (SO5 : stdout_file m5 (ps_so st)).
    { destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
      - eapply rw_cells_transport; [exact F1| exact MU5| exact WM5|]. unfold file_cells. subst W5. cbn. clear - Z4 Z5 CE DEP FRP AL. repeat split; lia.
      - eapply rw_cells_transport; [exact F3| exact MU5| exact WM5|]. subst W5. cbn. clear - Z4 Z5 CE DEP FRP AL. repeat split; lia. }
    assert (MC5 : MemInvSUc LIB LibRepP.hpP F d st m5 c).
    { eapply (minvc_close_arm LIB LibRepP.hpP LR_FRAME_LIBSU LR_VM_LIBSU F d d st st m m5 W5 S c c LA LBL);
        first [ exact V | exact REL | exact WF | exact CH | exact HP | exact C6B | (exists HA; exact LRX) | exact AEF | exact PAY | exact CFG
              | exact IB1 | exact IB2 | exact IB3 | exact ERR | exact UP | exact UR | exact SYS | exact SB | exact AUX | exact G23 | exact AOK
              | exact MU5 | exact WM5 | exact WA5 | exact SI3 | exact MEMI5 | exact ST2 | exact SO5 | exact SCR5 | exact V5 | reflexivity ]. }
    assert (SD24m5 : rw_cells psegsUS m5 (PDSL_STATICS + 24) [C8 (Z_to_bv 64 (A3 + 16))]).
    { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SDC| exact MU5| exact WM5|].
      subst W5; cbn; clear - Z4 Z5 CE DEP FRP; repeat split; lia. }
    assert (PR5 : presSU F (fun a => pdl <= a < pdl + 4) m m5).
    { eapply (presSU_dgdSU F st LA LBL m m5 W5 S pdl); [exact HP| exact AOK| exact MU5| exact WM5| clear - DEP FRP; lia| | exact SI3].
      subst W5. unfold SU_DS_FRAME. constructor; [right; right; left; reflexivity|].
      constructor; [cbn; right; left; lia|]. constructor; [cbn; left; lia| constructor]. }
     
    unfold dgd_postOSU. rewrite EGD.
    exists u0, u1, u2, r1, r2, r3, r4, r5, r6, r7, u3, u4, u5, u6, fc5, m5.
    split; [reflexivity|]. split; [exact FRM5|]. split; [exact RCR|].
    split; [exact MC5|]. split; [exact DLC5|]. split; [exact DDL|]. split; [exact DDB|].
    split; [exact SD24m5|]. split; [exact DICTB5|]. split; [exact FRC5| exact PR5].
  Qed.
End DgdSiteProofSU.
