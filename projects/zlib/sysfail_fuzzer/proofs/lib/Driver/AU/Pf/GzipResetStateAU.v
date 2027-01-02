(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells Mem Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipResetStream GzWrite_m GzDinvFacts GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzDeflBridgeP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14 ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzDeflCallSAU GzDeflCvSAU GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDeflateUpdateAU GzipCompressErrorStateAU.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Import ListNotations.
Local Open Scope Z_scope.

Section State.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation dr := GzRepsCAU.gz_defrepCA.
  #[local] Abbreviation ir := GzRepsCAU.gz_infrepCA.
  Lemma after L R st lb lbl fk m m' sp d p g z ds ds' zr b os k q inp tail :
    let map := bmapA (DState.d_blocks d) lbl in let blocks := GzCallAU.gz_blocksA lb lbl fk in
    let X := GzDeflCvSAU.gzd_cv_winA map (p+136) ds (ab3_addr k+q) (gz_avail_out g) in
    Heap.AHEAP AI L R st blocks m -> Heap.AHEAP AI L R st blocks m' ->
    GzCallInstSAU.gzc_apresA AI blocks sp (fun a => X a \/ GzCallAU.gz_xsysA
      GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA (wa GzCallInstSAU.gzc_RATPA) a) m m' ->
    GzWriteSAU.gz_whandle_cAU dr ir m d lbl p g -> gz_size g <> 0 -> gz_direct g=0 ->
    gz_strm g = GzDef z ds -> gz_out g = Some (b,os) -> map b = Some k -> gz_next_out g = GpBuf q ->
    0 <= gz_avail_in g -> 0 <= gz_avail_out g -> Api14.deflateReset14_m ds (ZIface.mkZCall [] 0 z) = (ds',zr) ->
    dr m' map (p+136) (ZIface.zr_strm zr) ds' ->
    rw_cells psegsAUS m (p+136) [C8 (wa inp)] ->
    GzDeflCallSAU.gzd_cursorsA m' (p+136) inp (gz_avail_in g) (ab3_addr k+q) (gz_avail_out g) ->
    rw_cells psegsAUS m' (ab3_addr k+q) [CB (Z.to_nat (gz_avail_out g)) tail] ->
    GzipCompressErrorStateAU.state m d lbl g m' d lbl (GzWrite_m.reset_strm g) p.
  Proof.
    intros map blocks X heap heap' frame (mode & rep & have & (well & input_field) & owned) size dir stream output found next
      in_nonneg out_nonneg model defrep field cursors room.
    pose proof (GzipResetStream.well _ _ _ _ _ size dir stream model well) as relaxed.
    pose proof ((proj1 (proj2 (proj2 well))) z ds stream) as [checked old_inv].
    pose proof (proj1 well) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ready).
    destruct (ready size) as (capacity & _ & _ & _ & compressed).
    destruct (compressed dir) as (b0 & os0 & z0 & ds0 & q0 & ob & len & _ & live & _ & _ & _ & _ & nq & _ & _ & _ & available).
    rewrite output in ob. injection ob as <- <-. rewrite next in nq. injection nq as <-.
    pose proof (GzDinvFacts.reset14m_fields ds (ZIface.mkZCall [] 0 z) checked) as props. rewrite model in props.
    destruct props as (_ & _ & ids).
    pose proof ((proj1 (proj2 (proj2 relaxed))) (ZIface.zr_strm zr) ds' eq_refl) as (_ & _ & _ & _ & _ & _ & _ & allocated).
    set (new := gz_set_strm (GzDef (ZIface.zr_strm zr) ds') g).
    assert (curs : GzDeflCallSAU.gzd_cursorsA m' (p+136) (inp+0) (gz_avail_in g-0)
        (ab3_addr k+q+GzWrite_m.zlen []) (gz_avail_out g-GzWrite_m.zlen [])).
    { change (GzWrite_m.zlen []) with 0. now rewrite !Z.add_0_r,!Z.sub_0_r. }
    assert (written : rw_cells psegsAUS m' (ab3_addr k+q) [CB 0 [];CB (Z.to_nat (gz_avail_out g-0)) tail]).
    { rewrite Z.sub_0_r. eapply InitMem.rw_cells_recast; [exact room| | |].
      - exact (conj eq_refl (proj1 (proj1 room))).
      - reflexivity.
      - reflexivity. }
    destruct (GzipDeflateUpdateAU.representation dr ir L R st st lb lbl fk m m' sp map p g z ds (ZIface.zr_strm zr) ds'
      [] 0 b os k q inp tail heap heap' frame rep owned mode size stream output found next ltac:(lia) ltac:(lia)
      out_nonneg (Forall_nil _) ids allocated defrep field (input_field size) curs written)
      as (kept & physical & own' & cursor).
    rewrite (GzipResetStream.empty_update _ _ _ _ _ _ output next) in physical,own',cursor. fold new in physical,own',cursor,relaxed.
    assert (updated : GzWrite_m.reset_strm g = new).
    { unfold GzWrite_m.reset_strm. now rewrite stream,model. }
    rewrite updated. split; [exact (conj mode (conj physical (conj have (conj (conj relaxed (fun _ => cursor)) own'))))|].
    split; [split; intros i s found_; exists s; exact (conj found_ eq_refl)|].
    split.
    - intros (_ & _ & _ & (wok & _) & _).
      pose proof (proj1 (GzCompRunPf.rs_keep _ wok)) as strict. rewrite updated in strict.
      exact (conj mode (conj physical (conj have (conj (conj strict (fun _ => cursor)) own')))).
    - split; [apply Z.le_refl|]. split; [intros a ptr _; now exists a|exact kept].
  Qed.
End State.
