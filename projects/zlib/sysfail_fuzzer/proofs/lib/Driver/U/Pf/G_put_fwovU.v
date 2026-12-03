(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzReadM GzPut_m GzWriteRun GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS GzRunFacts GzErrorRun GzPutRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzDpostSeqP GzOpenS ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsP GzRoLitP GzStrKeptRoP GzKeepSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzPutSUw GzOpenSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzFwriteWalkU G_put_jalU G_gzrep_fieldsU G_put_nrU G_put_postU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require G_put_call3U G_put_kitU G_put_fwU G_lkeep2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Ltac zs_idioms ::=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
#[local] Ltac zs_idioms_in H ::=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
Local Notation wz z := (Z_to_bv 64 z).

Lemma fw_z_ov : forall (g : gzst) (buf : Z) (src : list Z) (size nitems : Z) (d : DS) (st : PState)
    (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  GzPut_m.gz_guard_w g = true -> size <> 0 -> 2^64 <= size * nitems ->
  implM DUSImg.psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
    (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g Z_OK None)
                 (fun a => ZIface.sbind (GzErrorS.gz_error_h hk a GzWrite_m.ZW_STREAM_ERROR (Some GzPut_m.MSG_SIZET))
                             (fun g2 => ZIface.sret (0, g2)))) d) st Q ms ->
  implM DUSImg.psegsUS (GzPutSUw.gzfwrite_zU g buf src size nitems d) st Q ms.
Proof.
  intros g buf src size nitems d st Q ms HG SN OV H.
  unfold GzPutSUw.gzfwrite_zU, GzPut_m.gzfwrite_m. rewrite HG.
  assert (E : (negb (size =? 0) && (GzPut_m.SIZE_T_MOD <=? size * nitems)) = true).
  { apply andb_true_iff. split; [apply negb_true_iff, Z.eqb_neq; exact SN | apply Z.leb_le; unfold GzPut_m.SIZE_T_MOD; lia]. }
  rewrite E. exact H.
Qed.

Definition img_bytesF (a : Z) (n : nat) : list byte :=
  map (fun i => match seg_rom DUSImg.psegsUS (Mem.wa (a + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end)
    (seq 0 n).
Definition lit_slackF : list byte :=
  img_bytesF (AddrUS.a_gzfwrite_1 + Z.of_nat (length GzPut_m.MSG_SIZET) + 1)
    (Z.to_nat ((- (AddrUS.a_gzfwrite_1 + Z.of_nat (length GzPut_m.MSG_SIZET) + 1)) mod 8)).

Lemma lit_factsF :
  GzRoLitP.ro_bytesb DUSImg.psegsUS AddrUS.a_gzfwrite_1 (zbytes (GzPut_m.MSG_SIZET ++ [0]) ++ lit_slackF) = true
  /\ GzRoLitP.ro_bytesb DUSImg.psegsUS (AddrUS.a_gzfwrite_1 + Z.of_nat (length GzPut_m.MSG_SIZET) + 1) lit_slackF = true
  /\ (- (AddrUS.a_gzfwrite_1 + Z.of_nat (length GzPut_m.MSG_SIZET) + 1)) mod 8 <= Z.of_nat (length lit_slackF)
  /\ Z.of_nat (length (zbytes (GzPut_m.MSG_SIZET ++ [0]) ++ lit_slackF))
     = Z.of_nat (length GzPut_m.MSG_SIZET) + 1 + Z.of_nat (length lit_slackF)
  /\ 0 < AddrUS.a_gzfwrite_1
  /\ AddrUS.a_gzfwrite_1 + Z.of_nat (length GzPut_m.MSG_SIZET) + 1 + Z.of_nat (length lit_slackF) <= 2^47.
Proof. vm_compute. repeat split; try reflexivity; discriminate. Qed.

Lemma lit_ok : forall z, (0 <=? z) && (z <? 2^64) && (z mod 2 =? 0) = true -> 0 <= z < 2^64 /\ z mod 2 = 0.
Proof.
  intros z H. apply andb_prop in H. destruct H as (H & H3). apply andb_prop in H. destruct H as (H1 & H2).
  apply Z.leb_le in H1. apply Z.ltb_lt in H2. apply Z.eqb_eq in H3. lia.
Qed.

Section PutFwOv.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZERROR_STACK_S : Z.
  Hypothesis HERRD : @GzOpenSU.gz_error_spec_sU_stmtD rc DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep
    sched_fp rauxv_okS str_out RATPS prelro0S rclientS AddrUS.f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S.
  Hypothesis GE0 : 0 <= GZERROR_STACK_S.
  Hypothesis LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis BKEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis L1 : GzCallP.GZ_RHEAP_FRAME DUSImg.psegsUS RHEAP.
  Hypothesis L2 : GzCallP.GZ_RHEAP_BELOW RHEAP.
  Hypothesis L3 : GzCallP.GZ_RPRES_STK DUSImg.psegsUS rpresS.
  Hypothesis L4 : GzCallP.GZ_RAUXV_FRAME DUSImg.psegsUS rauxv_okS.
  Hypothesis L5 : GzCallP.GZ_SCHED_FRAME DUSImg.psegsUS sched_rep sched_fp.
  Hypothesis L6 : GzCallP.GZ_SCHED_BELOW sched_fp.
  Hypothesis PRF : GzCallP.GZ_PRELRO_FRAME DUSImg.psegsUS prelro0S.
  Hypothesis TLSB : @GzDpostSeqP.GZ_TLS_BELOW rc RATPS.
  Hypothesis TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis WEAK : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis HAX : GzCallP.GZ_HEAP_APART_XSYS AddrUS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis RBLK : GzCallP.GZ_RPRES_BLK DUSImg.psegsUS rpresS.
  Hypothesis RCLI : GzCallP.GZ_RPRES_CLIENT DUSImg.psegsUS rpresS rclientS.
  Hypothesis RCAB : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis PRR : GzCallP.GZ_PRELRO_RPRES AddrUS.d_fabsent RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis TLSC : GzCallP.GZ_TLS_CLIENT AddrUS.d_fabsent sched_fp RATPS rclientS.
  Hypothesis TLST : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis FDH : GzStateP.GZ_DEFREP_HEAP_FRAME DUSImg.psegsUS gz_defrep.
  Hypothesis FIH : GzStateP.GZ_INFREP_HEAP_FRAME DUSImg.psegsUS gz_infrep.

  Theorem gzfwrite_ov : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                                  : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
      (buf size nitems : Z) (src : list Z) (D TICKS lo B SP : Z),
    0 <= SP < 2^64 -> 48 + GZERROR_STACK_S <= D -> 2 * GzOpenS.GZERROR_TICKS <= TICKS ->
    GzPut_m.gz_guard_w g = true ->
    bv_unsigned a3 = p -> 0 < p -> p mod 8 = 0 -> bv_unsigned a0 = buf -> bv_unsigned a1 = size -> bv_unsigned a2 = nitems ->
    size <> 0 -> 2^64 <= size * nitems ->
    gzrep DUSImg.psegsUS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
    (gz_mode g = GZ_WRITE -> gz_have g = 0 /\ GzCallP.gz_whinv DUSImg.psegsUS m (bmapS (DState.d_blocks d) LBL) p g) ->
    GzPutSUw.ro_msg_okU sched_fp str_out rclientS tp AddrUS.a_gzfwrite_1 GzPut_m.MSG_SIZET ->
    @GzCallP.gz_call_pre rc DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d
      LB LBL ra (wz SP) tp fc lo B ->
    implM DUSImg.psegsUS (GzPutSUw.gzfwrite_zU g buf src size nitems d) st
      (GzPutSUw.gzput_postU RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep
         ra (wz SP) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m)
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrUS.f_gzfwrite) fc None m (seg_rom DUSImg.psegsUS)).
  Proof.
    intros until SP. intros SPR DGE TKG HG Ha3 P0 P8 Ha0 Ha1 Ha2 SN OV Hrep Hheap Hw HMSG Hpre.
    assert (A3 : a3 = wz p) by (rewrite <- Ha3; symmetry; apply Z_to_bv_bv_unsigned).
    assert (A0 : a0 = wz buf) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (A1 : a1 = wz size) by (rewrite <- Ha1; symmetry; apply Z_to_bv_bv_unsigned).
    assert (A2 : a2 = wz nitems) by (rewrite <- Ha2; symmetry; apply Z_to_bv_bv_unsigned).
    pose proof (zr_word a1) as R1. pose proof (zr_word a2) as R2. unfold inr64 in R1, R2.
    rewrite Ha1 in R1. rewrite Ha2 in R2. subst a0 a1 a2 a3.
    pose proof HG as HG0.
    unfold GzPut_m.gz_guard_w in HG. apply andb_prop in HG. destruct HG as (HM & HEA). apply Z.eqb_eq in HM.
    assert (ATOP0 : 0 <= ATOP) by (pose proof (@ATOP_lo rc) as AT; lia).
    assert (USP : bv_unsigned (wz SP) = SP) by (apply unsigned_lit; lia).
    pose proof Hpre as Hpre0.
    assert (LK0 : lbl_relS (DState.d_blocks d) LBL /\
                  Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d))
      by (destruct Hpre0 as ((_ & R0 & _) & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (IDS & _))); exact (conj R0 IDS)).
    destruct Hpre as (Hdpre & Hxpre).
    pose proof Hdpre as Hdpre0.
    destruct Hdpre as (HR & _ & _ & _ & _ & (_ & HSTK & HLO & HMI & HSYS & _) & (_ & HEW & _) & _ & HATOP & _).
    destruct Hxpre as (HTP & _ & _ & _ & _ & _ & _ & _ & _ & HALT & _).
    rewrite USP in HSTK, HLO, HSYS, HEW.
    assert (U48 : bv_unsigned (wz (SP + -48)) = SP + -48) by (apply unsigned_lit; lia).
    assert (LOS : lo <= SP + -48) by (clear - HLO DGE GE0; lia).
    pose proof (G_put_nrU.gzrep_bounds _ _ _ _ _ _ Hrep) as (P0' & PB).
    destruct (G_gzrep_fieldsU.gzrep_wfields gz_defrep gz_infrep _ _ _ _ Hrep) as (CM & CS & CA & CK & CE & CI & CP & RG).
    unfold gz_ranges, gz_s32 in RG.
    set (L := bmapS (DState.d_blocks d) LBL) in *.
    pose proof Hrep as Hrep1.
    destruct Hrep1 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                       HBI & _ & _ & _ & _ & _ & _ & _ & _ & _ & HAP).
    assert (FPB : forall x, gzfp L p g x -> 0 <= x < ATOP)
      by (apply (G_put_fwU.fp_below RHEAP gz_defrep gz_infrep L2 st (LB ++ LBL) m L p g LBL HR
                   (incl_appr LB (incl_refl LBL)) Hrep Hheap)).
    assert (PAT : p + 248 <= ATOP) by (pose proof (FPB (p + 247) ltac:(left; lia)); lia).
    destruct (Hw HM) as (HH & HWI).
    pose proof (proj1 HWI) as HWOK.
    pose proof (G_put_kitU.errx_fp L p g HAP HBI) as XINC.
    destruct (lit_ok GzFwriteWalkU.FW_64 ltac:(vm_compute; reflexivity)) as (E6r & E6c).
    destruct (lit_ok GzFwriteWalkU.FW_80 ltac:(vm_compute; reflexivity)) as (E8r & E8c).
    assert (MA : 0 < AddrUS.a_gzfwrite_1 < 2^64).
    { assert (MA' : (0 <? AddrUS.a_gzfwrite_1) && (AddrUS.a_gzfwrite_1 <? 2^64) = true) by (vm_compute; reflexivity).
      apply andb_prop in MA'. destruct MA' as (MA1 & MA2). apply Z.ltb_lt in MA1, MA2. lia. }
    assert (MLEN : Z.of_nat (length GzPut_m.MSG_SIZET) <= 40) by (vm_compute; discriminate).
    apply fw_z_ov; [exact HG0 | exact SN | exact OV |].
    eapply implM_evt; [| intros ms' Hms; exact Hms].
    apply (GzFwriteWalkU.fw_pro _ SP lo); [exact HMI | exact HSTK | clear - LOS; lia |].
    intros m1 j MU1 WM1 MI1 ST1 FR1.
    assert (TR1 : forall A cs, p <= A -> A + Z.of_nat (cells_size cs) <= p + 248 -> rw_cells DUSImg.psegsUS m A cs ->
                    rw_cells DUSImg.psegsUS m1 A cs).
    { intros A cs HA1 HA2 RC. eapply Frame.rw_cells_transport; [exact RC | exact MU1 | exact WM1 |].
      cbn [Frame.disjoint_from]. split; [clear - HA2 PAT HATOP LOS; lia | exact I]. }
    assert (CM1 : rw_cells DUSImg.psegsUS m1 (p + 24) [C4 (wz (gz_mode g))])
      by (apply TR1; [lia | cbn [cells_size csize]; lia | exact CM]).
    assert (CE1 : rw_cells DUSImg.psegsUS m1 (p + 120) [C4 (wz (gz_err g))])
      by (apply TR1; [lia | cbn [cells_size csize]; lia | exact CE]).
    assert (CA1 : rw_cells DUSImg.psegsUS m1 (p + 76) [C4 (wz (gz_again g))])
      by (apply TR1; [lia | cbn [cells_size csize]; lia | exact CA]).
    assert (KEEP1 : forall x, gzfp L p g x -> m1 (wa x) = m (wa x))
      by (apply (G_put_fwU.fp_kept m m1 L p g lo (SP + -48) SP MU1 HATOP ltac:(lia) ltac:(lia) ltac:(lia) FPB)).
    assert (CP0 : @GzCallP.gz_call_pre rc DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                    GZERROR_STACK_S GzOpenS.GZERROR_TICKS m1 st d LB LBL (wz GzFwriteWalkU.FW_64) (wz (SP + -48)) tp fc lo B).
    { eapply (GzDpostSeqP.gz_call_pre_push DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep sched_fp rauxv_okS
                RATPS prelro0S L1 L4 L5 L6 PRF TLSB D TICKS GZERROR_STACK_S GzOpenS.GZERROR_TICKS m m1 st d LB LBL ra
                (wz GzFwriteWalkU.FW_64) (wz SP) tp fc (SP + -48) lo B Hpre0).
      all: rewrite ?USP.
      all: try exact GE0; try exact MU1; try exact WM1; try exact MI1; try exact ST1.
      all: try (clear - HLO DGE GE0 SPR; lia).
      all: try (unfold GzOpenS.GZERROR_TICKS in *; lia).
      all: rewrite unsigned_lit by exact E6r; exact E6c. }
    assert (REP1 : gzrep DUSImg.psegsUS gz_defrep gz_infrep m1 L p g)
      by exact (G_put_fwU.rep_agree gz_defrep gz_infrep FDH FIH m m1 L L p g Hrep WM1 (fun _ _ => eq_refl) KEEP1).
    match goal with |- evt _ ?P _ =>
      assert (K44 : forall x14 x15 : word,
        evt DUSImg.psegsUS P
          (MS (mkR ra (wz (SP + -48)) gp tp t0 t1 t2 s0 s1 (wz buf) (wz size) (wz nitems) (wz p) x14 x15 a6 a7 s2 s3 s4 s5
                   s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz GzFwriteWalkU.FW_44) fc None m1 (seg_rom DUSImg.psegsUS)))
    end.
    { intros x14 x15.
      apply (GzFwriteWalkU.fw_pre _ p buf size nitems).
      apply G_put_jalU.fw_jal60. apply evt_done. cbv beta.
      eapply (G_put_call3U.call_err_dD RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS
                gz_defrep gz_infrep GZERROR_STACK_S HERRD (Z * gzst)
                (fun a (hk : GH) => ZIface.sbind (GzErrorS.gz_error_h hk a GzWrite_m.ZW_STREAM_ERROR (Some GzPut_m.MSG_SIZET))
                                      (fun g2 => ZIface.sret (0, g2)))
                8 8 (gz_blks (gz_error_m g Z_OK None None)) (fun _ _ => True)).
      - lia.
      - exact (conj P0 P8).
      - reflexivity.
      - unfold gz_s32, Z_OK. lia.
      - reflexivity.
      - exact (proj1 (proj2 HWOK)).
      - exact (proj2 (proj2 (proj2 HWOK))).
      - intros s Hs. discriminate Hs.
      - exact REP1.
      - exact Hheap.
      - exact CP0.
      - intros alloc. cbv beta.
        eapply (GzRunFacts.gz_runL_weaken 8 8 8 8); [lia | lia | intros rr k _; exact I |].
        exact (GzPutRunPf.refuse_runL g _ 0 GzPut_m.MSG_SIZET HWOK (Permutation_refl _) MLEN).
      - intros alloc. cbv beta.
        apply (GzRunFacts.gz_lfr_bind ZHooksD.G0
                 (fun hk => GzErrorS.gz_error_h hk (gz_error_m g Z_OK None alloc) GzWrite_m.ZW_STREAM_ERROR (Some GzPut_m.MSG_SIZET))
                 (fun g2 _ => ZIface.sret (0, g2))).
        + apply G_put_kitU.gz_error_lfr.
        + intros g2. apply GzRunFacts.gz_lfr_ret.
      -
        intros alloc d1 st1 ms1 F1 fc1 _ HP AN SC CF.
        rename F into F0, fc into fc0. rename F1 into F, fc1 into fc. cbv beta.
        set (g1 := gz_error_m g Z_OK None alloc) in *.
        destruct HP as (HP & _).
        destruct HP as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & LBL1
                        & EMS & HCP & HBK1 & HLK1 & HREP1 & HHEAP1).
        subst ms1.
        rewrite (MState.ret_pc_even GzFwriteWalkU.FW_64 E6r E6c).
        pose proof HCP as HCP0.
        destruct HCP as ((MI2 & STK2 & _ & HR2 & _ & RP2 & _ & _ & _ & HLST1) & _).
        rewrite U48 in STK2.
        set (LM1 := bmapS (DState.d_blocks d1) LBL1) in *.
        assert (HWOK1 : GzWriteRun.gz_wokw g1) by (apply GzErrorRun.gz_error_m_wokw; exact HWOK).
        assert (HM1 : gz_msg g1 = GzNoMsg) by reflexivity.
        pose proof HREP1 as HREP1'.
        destruct HREP1' as (pa1 & ma1 & ia1 & oa1 & nx1 & st01 & jk1 & hw1 & ef1 & rs1 & fn1 & ni1 & no1 & ao1 & pad11 & pad21
                            & zr11 & zr21 & HBI1 & RW1 & _).
        assert (CS2 : forall x, p <= x < p + 248 -> Mem.ro_addr DUSImg.psegsUS (Z_to_bv 64 x) = false).
        { intros x Hx. apply (GzRoLitP.rw_not_ro DUSImg.psegsUS m2 p _ x MI2 RW1).
          match type of RW1 with rw_cells _ _ _ ?cs =>
            assert (CSZ : Z.of_nat (cells_size cs) = 248) by (vm_compute; reflexivity) end.
          rewrite CSZ. exact Hx. }
        assert (FR2 : rw_cells DUSImg.psegsUS m2 (SP + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
        { apply (G_put_kitU.frame_keep rpresS sched_fp rclientS L6 RCLI RCAB (LB ++ LBL)
                   (bv_unsigned (wz (SP + -48))) _ tp m1 m2 (SP + -48) _ SP D lo RP2 FR1).
          all: try (rewrite U48; clear - HLO DGE GE0 SPR; lia).
          all: try (cbn [cells_size csize]; clear - HLO DGE GE0 SPR; lia).
          all: try (clear - HLO HATOP DGE GE0 SPR; lia).
          all: try exact HSYS; try exact HEW.
          all: intros a Xa; pose proof (FPB a (XINC a Xa)) as FX; first [clear - FX HATOP LOS; lia | lia]. }
        assert (CP1 : @GzCallP.gz_call_pre rc DUSImg.psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS
                        prelro0S GZERROR_STACK_S GzOpenS.GZERROR_TICKS m2 st1 d1 LB LBL1 (wz GzFwriteWalkU.FW_80)
                        (wz (SP + -48)) tp fc lo B).
        { eapply (GzDpostSeqP.gz_call_pre_next DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                    rauxv_okS RATPS prelro0S rclientS PRR RCLI TLSC GZERROR_STACK_S GzOpenS.GZERROR_TICKS GZERROR_STACK_S
                    GzOpenS.GZERROR_TICKS m1 st d LB LBL (wz GzFwriteWalkU.FW_64) (wz GzFwriteWalkU.FW_80)
                    (wz (SP + -48)) tp fc0 lo B _ st1 d1 m2 LBL1 fc CP0 HCP0).
          - exact (G_put_kitU.errx_blks L p g LB LBL HBI Hheap).
          - rewrite HTP.
            exact (GzDpostSeqP.gz_tls_off_X RHEAP RATPS TLST st (LB ++ LBL) m _ HR (G_put_kitU.errx_blks L p g LB LBL HBI Hheap)).
          - lia.
          - rewrite unsigned_lit by exact E8r. exact E8c.
          - exact SC.
          - exact CF.
          - lia.
          - unfold GzOpenS.GZERROR_TICKS in *. lia. }
        eapply implM_evt; [| intros ms' Hms; exact Hms].
        apply (GzFwriteWalkU.fw_chkO _ p buf size nitems); [lia | lia | lia |].
        apply G_put_jalU.fw_jal7c. apply evt_done. cbv beta.
        match goal with |- implM _ (ZHooksS.zliftS _ _ _ ?M _) _ _ _ =>
          assert (RUNC : GzRunFacts.gz_runL 8 8 ZHooksD.G0 M (gz_blks g1) (fun _ _ => True)) end.
        { eapply (GzRunFacts.gz_runL_weaken 8 8 8 8); [lia | lia | intros rr k _; exact I |].
          exact (GzPutRunPf.refuse_runL g _ 0 GzPut_m.MSG_SIZET HWOK (Permutation_refl _) MLEN). }
        pose proof CP1 as CP1'.
        destruct CP1' as ((_ & R1n & _ & _ & _ & (HSC1 & _) & _) & (_ & _ & _ & _ & _ & _ & _ & _ & HAL01 & HALT1 & _ & HIDS1)).
        assert (SW1 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1))) by exact (sys_cells_wf _ _ _ _ HSC1).
        assert (INCO : incl (gz_blks g1) (map fst (DState.d_blocks d1))).
        { intros b0 Ib. destruct (proj1 (proj2 HHEAP1) b0 Ib) as (k & Lk & _).
          exact (GzKeepSeqP.lookup_some_in_k _ b0 _ (LOOKUP _ _ b0 k R1n Lk)). }
        apply (G_lkeep2U.lkeep_wrap _ _ 8 8 (gz_blks g1) (fun _ _ => True) d1 st1 _ _ RUNC SW1 (proj1 HHEAP1) INCO
                 (proj2 HIDS1) (proj1 HIDS1) HAL01 ltac:(clear - HALT1; unfold GzOpenS.GZERROR_TICKS in HALT1; lia)).
        destruct lit_factsF as (RBF & RBSF & ALGF & LLF & APOSF & AENDF).
        assert (AUF : bv_unsigned (wz AddrUS.a_gzfwrite_1) = AddrUS.a_gzfwrite_1)
          by (apply unsigned_lit; clear - MA; lia).
        eapply (G_put_call3U.call_err_dD RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS
                  bmapS gz_defrep gz_infrep GZERROR_STACK_S HERRD (Z * gzst) (fun a (_ : GH) => ZIface.sret (0, a))
                  0 0 (gz_blks g) (fun _ _ => True)).
        + lia.
        + exact (conj P0 P8).
        + reflexivity.
        + unfold gz_s32, GzWrite_m.ZW_STREAM_ERROR. lia.
        +
          cbv beta iota. rewrite AUF.
          split; [exact (proj1 HMSG m2 MI2) |].
          split; [exact APOSF |].
          split; [exact MLEN |].
          exists lit_slackF.
          split; [split; [| exact ALGF] |].
          { apply (Mem.ro_bytes_at DUSImg.psegsUS m2 _ _ MI2); [clear - APOSF; lia | | exact (GzRoLitP.ro_bytesb_ok _ _ _ RBSF)].
            clear - AENDF; lia. }
          split.
          { unfold GzOpenS.kept_ro, GzStrKeptRoP.gz_str_kept_ro. intros x Hx. right.
            apply (GzRoLitP.ro_bytes_addr DUSImg.psegsUS _ AddrUS.a_gzfwrite_1 x (GzRoLitP.ro_bytesb_ok _ _ _ RBF)).
            rewrite LLF. clear - Hx; lia. }
          split.
          { unfold GzOpenS.msg_avoids_x. intros x Hx Gx.
            apply (G_put_kitU.errx_nomsg LM1 p g1 x HM1) in Gx.
            assert (ROx : Mem.ro_addr DUSImg.psegsUS (Z_to_bv 64 x) = true).
            { apply (GzRoLitP.ro_bytes_addr DUSImg.psegsUS _ AddrUS.a_gzfwrite_1 x (GzRoLitP.ro_bytesb_ok _ _ _ RBF)).
              rewrite LLF. clear - Hx; lia. }
            rewrite (CS2 x ltac:(clear - Gx; lia)) in ROx. discriminate ROx. }
          exact AENDF.
        + intros E. change (Z_OK = Z_MEM_ERROR) in E. unfold Z_OK, Z_MEM_ERROR in E. discriminate E.
        + destruct HWOK1 as (_ & _ & _ & HC1). exact HC1.
        + intros s Hs b. injection Hs as <-. apply GzPutRunPf.msg_req_ok; [| exact MLEN].
          destruct HWOK1 as (_ & _ & _ & HC). exact HC.
        + exact HREP1.
        + exact HHEAP1.
        + exact CP1.
        + intros alloc2. cbv beta. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
        + intros alloc2. cbv beta. apply GzRunFacts.gz_lfr_ret.
        +
          intros alloc2 d2 st2 ms2 F2 fc2 _ HP2 AN2 SC2 CF2.
          rename F into F1x, fc into fc1x. rename F2 into F, fc2 into fc. cbv beta.
          set (g2 := gz_error_m g1 GzWrite_m.ZW_STREAM_ERROR (Some GzPut_m.MSG_SIZET) alloc2) in *.
          destruct HP2 as (HP2 & _).
          destruct HP2 as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 & LBL2
                           & EMS2 & HCP2 & HBK2 & HLK2 & HREP2 & HHEAP2).
          subst ms2.
          apply G_put_nrU.put_nr_implM with (r := (0, g2)); [reflexivity |].
          rewrite (MState.ret_pc_even GzFwriteWalkU.FW_80 E8r E8c).
          pose proof HCP2 as HCP20.
          destruct HCP2 as ((MI3 & STK3 & _ & _ & _ & RP3 & _ & _ & _ & _) & _).
          rewrite U48 in STK3.
          destruct (GzErrorRun.gz_error_m_errmsg g1 GzWrite_m.ZW_STREAM_ERROR (Some GzPut_m.MSG_SIZET) alloc2)
            as (e2 & mm2 & EG2 & _ & _).
          fold g2 in EG2.
          assert (FR3 : rw_cells DUSImg.psegsUS m3 (SP + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
          { apply (G_put_kitU.frame_keep rpresS sched_fp rclientS L6 RCLI RCAB (LB ++ LBL1)
                     (bv_unsigned (wz (SP + -48))) _ tp m2 m3 (SP + -48) _ SP D lo RP3 FR2).
            all: try (rewrite U48; clear - HLO DGE GE0 SPR; lia).
            all: try (cbn [cells_size csize]; clear - HLO DGE GE0 SPR; lia).
            all: try (clear - HLO HATOP DGE GE0 SPR; lia).
            all: try exact HSYS; try exact HEW.
            all: intros a Xa; pose proof (G_put_kitU.errx_nomsg LM1 p g1 a HM1 Xa) as EX;
              first [clear - EX PAT HATOP LOS; lia | lia]. }
          set (P48 := fun a => p + 48 <= a < p + 56 \/ p + 136 <= a < p + 144).
          assert (KP1 : magree DUSImg.psegsUS P48 m m1).
          { intros a Ha Pa. apply (magree_of_munch DUSImg.psegsUS _ _ _ MU1 WM1 a Ha). cbn [Frame.outside].
            unfold P48 in Pa. split; [first [clear - Pa PAT HATOP LOS; lia | lia] | exact I]. }
          assert (KP2 : magree DUSImg.psegsUS P48 m1 m2).
          { apply (G_put_kitU.state_keep RHEAP rpresS sched_fp RATPS RBLK HAX st LB LBL m L p g _ _ tp m1 m2 P48
                     RP2 HR HTP HBI Hheap).
            intros a Pa. unfold P48 in Pa. split; [lia |]. intros [Xa | [Xa | (b & FB & (b' & k' & Ib & Lk & Rk))]];
              [lia | lia |].
            destruct Ib as [<- | []]. pose proof (HAP b k' (G_put_fwU.msg_freed_owned g b FB) Lk) as HAPb.
            first [clear - Pa Rk HAPb; lia | lia]. }
          assert (KP3 : magree DUSImg.psegsUS P48 m2 m3).
          { apply (G_put_kitU.state_keep RHEAP rpresS sched_fp RATPS RBLK HAX st1 LB LBL1 m2 LM1 p g1 _ _ tp m2 m3 P48
                     RP3 HR2 HTP HBI1 HHEAP1).
            intros a Pa. unfold P48 in Pa. split; [lia |]. intros Xa.
            destruct (G_put_kitU.errx_nomsg LM1 p g1 a HM1 Xa); lia. }
          pose proof (magree_trans DUSImg.psegsUS _ m m2 m3 (magree_trans DUSImg.psegsUS _ m m1 m2 KP1 KP2) KP3) as KP.
          match goal with |- evt _ ?Q _ =>
            assert (Kb8 : forall a1'' : word,
              evt DUSImg.psegsUS Q
                (MS (mkR (wz GzFwriteWalkU.FW_80) (wz (SP + -48)) gp tp u0 u1 u2 (wz p) (wz buf) (wz 0) a1'' b2 b3 b4 b5 b6 b7
                         (wz size) (wz nitems) s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
                    F (wz GzFwriteWalkU.FW_a8) fc None m3 (seg_rom DUSImg.psegsUS)))
          end.
          { intros a1''.
            apply (GzFwriteWalkU.fw_epi _ SP lo j ra s0 s1 s2 s3 m3); [exact MI3 | exact STK3 | lia | exact FR3 |].
            intros ST4. apply evt_done. cbv beta. intros OK13. unfold GzPutSUw.gzput_postU. cbv beta iota.
            exists u0, u1, u2, a1'', b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F, fc, m3, LBL2.
            split; [reflexivity |].
            split.
            {
              pose proof (GzDpostSeqP.gz_dpost_trans DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                            rauxv_okS TRANS WEAK LIST (wz (SP + -48)) tp LB LBL LBL1 LBL2 _ _ lo B m1 m2 m3 st1 st2 d1 d2
                            (proj1 HCP0) (proj1 HCP20) HLST1) as DT.
              eapply (GzDpostSeqP.gz_call_post_seq _ _ _ _ _ _ _ _ L1 L2 L3 L4 L5 L6 TRANS WEAK D m st d LB LBL (wz SP)
                        (wz (SP + -48)) tp lo B m1 m3 m3).
              - exact Hdpre0.
              - rewrite USP, U48. lia.
              - rewrite USP, U48. exact MU1.
              - exact WM1.
              - exact (conj DT (proj2 HCP20)).
              - rewrite USP, U48. apply munch_refl.
              - apply wmono_refl.
              - exact MI3.
              - rewrite USP, U48. exact (proj2 (Frame.stk_split DUSImg.psegsUS m3 lo (SP + -48) SP ST4 ltac:(lia))).
              - intros a [Xa | Xa]; [exact (XINC a Xa) |].
                left. destruct (G_put_kitU.errx_nomsg LM1 p g1 a HM1 Xa); lia. }
            split; [exact (G_lkeep2U.lkeep_comp RHEAP lbl_relS bmapS BKEEP NODUP d d1 d2 LBL LBL1 LBL2 LB st1 m2
                             (proj1 LK0) R1n HR2 HLK1 HLK2 OK13 (proj2 LK0) ltac:(clear - AN; lia)) |].
            split; [exact HREP2 |].
            split; [exact HHEAP2 |].
            split.
            - intros _. split; [rewrite EG2; exact HH |].
              apply (G_put_postU.whinv_keep gz_defrep gz_infrep m m3 L _ p g _ HWI Hrep HREP2).
              + rewrite EG2. reflexivity.
              + rewrite EG2. reflexivity.
              + rewrite EG2. reflexivity.
              + apply GzErrorRun.gz_error_m_wokw. exact HWOK1.
              + exact KP.
            - intros HRd. exfalso. rewrite EG2 in HRd. change (gz_mode g = GZ_READ) in HRd. rewrite HM in HRd.
              unfold GZ_WRITE, GZ_READ in HRd. discriminate HRd. }
          apply GzFwriteWalkU.fw_after. apply GzFwriteWalkU.fw_zero. apply Kb8. }
    destruct (Z.eq_dec (gz_err g) 0) as [E0 | EN].
    - rewrite HM in CM1. unfold GZ_WRITE in CM1. rewrite E0 in CE1.
      apply (GzFwriteWalkU.fw_pass0 _ p); [exact P0 | exact PB | exact P8 | exact CM1 | exact CE1 | apply K44].
    - apply orb_prop in HEA. destruct HEA as [HE0 | HA0].
      { apply Z.eqb_eq in HE0. unfold Z_OK in HE0. contradiction. }
      apply negb_true_iff, Z.eqb_neq in HA0.
      rewrite HM in CM1. unfold GZ_WRITE in CM1.
      apply (GzFwriteWalkU.fw_pass1 _ p (gz_err g) (gz_again g)); try assumption; try lia. apply K44.
  Qed.
End PutFwOv.
