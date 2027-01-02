(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Arr Cells Frame Mem Step SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS DslZlibDS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS GzOpenM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzOpenArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A35_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require BuildModeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require build_mode_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A35_lib SU_A35_proof.
Import ListNotations.
Local Open Scope Z_scope.
Definition path (raw:list Z) := firstn (DeflateApi2.zstrlen raw) raw.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation encode := (map (Z_to_bv 8)).
Section Path.
  Context {rc:runConstT} (resv:list (Z*Z)).
  Definition after_path : option (list Z) -> MD PStateA AsanCtrl.aptr zt zobj Z :=
    ltac:(let op := eval unfold GzOpenArmS.op_gz_open in
       (@GzOpenArmS.op_gz_open PStateA AsanCtrl.aptr (amallocD resv) afreeD psa_so set_so_psa) in
       lazymatch op with bindD _ ?tail => exact tail end).
  Definition call ps mode := ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0 (fun hk => GzOpenM.gzopen_m hk ps mode).
  #[local] Abbreviation kill := (@z_killS PStateA AsanCtrl.aptr (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)).
  Definition action (r:option GzStateS.gzst) (rw:Z) (d:DS) := match r with
    | None => @retD _ _ _ _ _ DslState.DSL_LIBERR d
    | Some g => bindD (dsl_hput DslZlib.Lz kill K_GZ (Some (ZO_gz g)) (if rw=?0 then GZ_R else rw))
                      (fun _=>retD DslState.DSL_OK) d end.
  Definition path_tail (ps mode:list Z) rw r (d:DS) := bindD (znote psa_so set_so_psa
    (SU_A35_note.go35_line mode (zlength ps) (match r with Some _=>1|None=>0 end) (sysm_nfds (zt_sys (d_t d)))))
    (fun _=>action r rw) d.
  Lemma step raw d body rw pc :
    Forall (fun c=>0<=c<256) (d_prog d) -> 0<=d_pc d<=d_fe d ->
    build_mode_siteSU.build_mode_funU (d_fe d) (to_bytes (d_prog d)) (d_pc d)=(body,rw,pc) ->
    after_path (Some raw) d =
      bindD (call (path raw) body)
        (path_tail (path raw) body rw) (sd_pc d pc).
  Proof.
    intros bytes bound model. unfold after_path.
    unfold bindD at 1. rewrite BuildModeModel.run by assumption. rewrite model.
    apply functional_extensionality;intro s. rewrite mbind_mret. cbn [fst snd].
    cbv beta iota zeta delta [bindD]. f_equal. f_equal.
    apply functional_extensionality;intros [r dx]. cbn [fst snd].
    apply functional_extensionality;intro st. unfold tget,pureD. rewrite mbind_mret. destruct r;reflexivity.
  Qed.
  Lemma prefix segs raw m ptr :
    In 0 raw -> Forall (fun b=>0<=b<256) raw -> 1<=zlength raw<=256 ->
    rw_cells segs m ptr [CB (length raw) (to_bytes raw)] ->
    bytes_at segs m ptr (encode (path raw)++[Z_to_bv 8 0]) /\
    Forall (fun b=>0<b<256) (path raw) /\ zlength (path raw)+1<=zlength raw.
  Proof.
    intros nul values len cell.
    destruct (SU_A35_proof.path_split35 raw nul) as [split size].
    apply rw_cells_bytes_at in cell. cbn [cells_bytes cbytes] in cell;rewrite app_nil_r in cell.
    unfold to_bytes in cell. rewrite split in cell. apply bytes_at_app in cell as [head tail].
    split;[rewrite map_app in head;exact head|].
    split;[exact (SU_A35_lib.zstrlen_bytes35 raw values)|unfold zlength,path;lia].
  Qed.
End Path.
