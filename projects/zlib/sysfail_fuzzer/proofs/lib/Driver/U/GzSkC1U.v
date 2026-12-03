(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzSeekM GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS ZliftSKitP ZliftReplayZF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRewindCaseU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma seek_refuse_run : forall garb g off wh (d : DS),
  GzSeekM.gzseek64_plan g off wh = GzSeekM.SkRefuse ->
  GzSeekM.gzseek64_m (ZHooksS.hooksS garb) g off wh (ZHooksS.gs0 d) = Prog.MRet ((-1, g), ZHooksS.gs0 d).
Proof. intros garb g off wh d HP. unfold GzSeekM.gzseek64_m. rewrite HP. reflexivity. Qed.

Lemma seek_tail_run : forall garb g off wh pos (d : DS),
  GzSeekM.gzseek64_plan g off wh = GzSeekM.SkTail pos ->
  GzSeekM.gzseek64_m (ZHooksS.hooksS garb) g off wh (ZHooksS.gs0 d) = Prog.MRet (GzSeekM.gz_seek_tail g pos, ZHooksS.gs0 d).
Proof. intros garb g off wh pos d HP. unfold GzSeekM.gzseek64_m. rewrite HP. reflexivity. Qed.

 
Lemma seek_pure_implM : forall (g : gzst) off wh (d : DS) st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms
    (res : Z * gzst),
  GzSeekM.gzseek64_m (ZHooksS.hooksS ZHooksD.G0) g off wh (ZHooksS.gs0 d) = Prog.MRet (res, ZHooksS.gs0 d) ->
  evt psegsUS (Q (res, d) st) ms -> implM psegsUS (GzSeekPS.gzseek64_z g off wh d) st Q ms.
Proof.
  intros g off wh d st Q ms res HR HE. unfold GzSeekPS.gzseek64_z.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS _ ZHooksD.G0
                  (fun hk => GzSeekM.gzseek64_m hk g off wh) d res (ZHooksS.gs0 d) st Q ms HR)).
  cbn [ZHooksS.gs_log ZHooksS.gs0 rev ZHooksD.replayD].
  change (implM psegsUS (DslMonad.bindD (DslMonad.modifyD (ZliftSKitP.zexit (ZHooksS.gs0 d)))
                                       (fun _ => DslMonad.retD res) d) st Q ms).
  apply ZcLift.implMD_modify_l. rewrite ZliftSKitP.zexit_gs0. apply implM_ret. exact HE.
Qed.

 
Lemma seek_copy_fail_run : forall garb g off wh disp pos (d : DS) e' s',
  GzSeekM.gzseek64_plan g off wh = GzSeekM.SkCopy disp pos ->
  SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) disp
    SysState.SEEK_CUR = (-1, e', s') ->
  GzSeekM.gzseek64_m (ZHooksS.hooksS garb) g off wh (ZHooksS.gs0 d) =
    Prog.MRet ((-1, g), ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s' e' []).
Proof.
  intros garb g off wh disp pos d e' s' HP HL. unfold GzSeekM.gzseek64_m. rewrite HP.
  unfold ZIface.sbind. cbn [ZHooksS.hooksS ZHooksS.gh_lseek].
  unfold ZHooksS.sys_step, ZHooksS.gs0. cbn [ZHooksS.gs_sys ZHooksS.gs_errno].
  rewrite HL. reflexivity.
Qed.

Lemma seek_copy_fail_implM : forall (g : gzst) off wh disp pos (d : DS) st
    (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms e' s',
  GzSeekM.gzseek64_plan g off wh = GzSeekM.SkCopy disp pos ->
  SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) disp
    SysState.SEEK_CUR = (-1, e', s') ->
  evt psegsUS (Q ((-1, g), ZliftSKitP.zexit (ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s' e' []) d) st) ms ->
  implM psegsUS (GzSeekPS.gzseek64_z g off wh d) st Q ms.
Proof.
  intros g off wh disp pos d st Q ms e' s' HP HL HE. unfold GzSeekPS.gzseek64_z.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS _ ZHooksD.G0
                  (fun hk => GzSeekM.gzseek64_m hk g off wh) d (-1, g) _ st Q ms
                  (seek_copy_fail_run ZHooksD.G0 g off wh disp pos d e' s' HP HL))).
  cbn [ZHooksS.gs_log ZHooksS.gs_with rev ZHooksD.replayD].
  apply ZcLift.implMD_modify_l. exact HE.
Qed.

 
Lemma seek_copy_ok_run : forall garb g off wh disp pos (d : DS) r s',
  GzSeekM.gzseek64_plan g off wh = GzSeekM.SkCopy disp pos ->
  SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) disp
    SysState.SEEK_CUR = (r, DslZlibS.zt_errno (DState.d_t d), s') ->
  r <> -1 -> gz_msg_freed g = None ->
  GzSeekM.gzseek64_m (ZHooksS.hooksS garb) g off wh (ZHooksS.gs0 d) =
    Prog.MRet ((pos, GzSeekM.gz_seek_copy g pos),
               ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s' (DslZlibS.zt_errno (DState.d_t d)) []).
Proof.
  intros garb g off wh disp pos d r s' HP HL HR HF. unfold GzSeekM.gzseek64_m. rewrite HP.
  unfold ZIface.sbind. cbn [ZHooksS.hooksS ZHooksS.gh_lseek].
  unfold ZHooksS.sys_step, ZHooksS.gs0. cbn [ZHooksS.gs_sys ZHooksS.gs_errno].
  rewrite HL. cbn [Prog.mbind fst snd]. destruct (r =? -1) eqn:E; [apply Z.eqb_eq in E; contradiction|].
  unfold GzErrorS.gz_msg_free_h. rewrite HF. reflexivity.
Qed.

Lemma seek_copy_ok_implM : forall (g : gzst) off wh disp pos (d : DS) st
    (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms r s',
  GzSeekM.gzseek64_plan g off wh = GzSeekM.SkCopy disp pos ->
  SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) disp
    SysState.SEEK_CUR = (r, DslZlibS.zt_errno (DState.d_t d), s') ->
  r <> -1 -> gz_msg_freed g = None ->
  evt psegsUS (Q ((pos, GzSeekM.gz_seek_copy g pos),
                 ZliftSKitP.zexit (ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s'
                                     (DslZlibS.zt_errno (DState.d_t d)) []) d) st) ms ->
  implM psegsUS (GzSeekPS.gzseek64_z g off wh d) st Q ms.
Proof.
  intros g off wh disp pos d st Q ms r s' HP HL HR HF HE. unfold GzSeekPS.gzseek64_z.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS _ ZHooksD.G0
                  (fun hk => GzSeekM.gzseek64_m hk g off wh) d (pos, GzSeekM.gz_seek_copy g pos) _ st Q ms
                  (seek_copy_ok_run ZHooksD.G0 g off wh disp pos d r s' HP HL HR HF))).
  cbn [ZHooksS.gs_log ZHooksS.gs_with rev ZHooksD.replayD].
  apply ZcLift.implMD_modify_l. exact HE.
Qed.

 
Lemma seek_copy_msg_run : forall garb g off wh disp pos (d : DS) r s' b,
  GzSeekM.gzseek64_plan g off wh = GzSeekM.SkCopy disp pos ->
  SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) disp
    SysState.SEEK_CUR = (r, DslZlibS.zt_errno (DState.d_t d), s') ->
  r <> -1 -> gz_msg_freed g = Some b ->
  GzSeekM.gzseek64_m (ZHooksS.hooksS garb) g off wh (ZHooksS.gs0 d) =
    Prog.MRet ((pos, GzSeekM.gz_seek_copy g pos),
               ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s' (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZF b]).
Proof.
  intros garb g off wh disp pos d r s' b HP HL HR HF. unfold GzSeekM.gzseek64_m. rewrite HP.
  unfold ZIface.sbind. cbn [ZHooksS.hooksS ZHooksS.gh_lseek].
  unfold ZHooksS.sys_step, ZHooksS.gs0. cbn [ZHooksS.gs_sys ZHooksS.gs_errno].
  rewrite HL. cbn [Prog.mbind fst snd]. destruct (r =? -1) eqn:E; [apply Z.eqb_eq in E; contradiction|].
  unfold GzErrorS.gz_msg_free_h. rewrite HF. cbn [ZHooksS.hooksS ZHooksS.gh_free].
  unfold ZHooksS.tramp_free. reflexivity.
Qed.

Lemma seek_copy_msg_implM : forall (g : gzst) off wh disp pos (d : DS) st
    (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms r s' b pid n,
  GzSeekM.gzseek64_plan g off wh = GzSeekM.SkCopy disp pos ->
  SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) disp
    SysState.SEEK_CUR = (r, DslZlibS.zt_errno (DState.d_t d), s') ->
  r <> -1 -> gz_msg_freed g = Some b -> ZHooksD.blk_lookup b (d_blocks d) = Some (pid, n) ->
  implM psegsUS (raw_free pid) st
    (fun _ s1 ms1 => evt psegsUS (Q ((pos, GzSeekM.gz_seek_copy g pos), GzRewindCaseU.rw_msg_dexit d s' b) s1) ms1) ms ->
  implM psegsUS (GzSeekPS.gzseek64_z g off wh d) st Q ms.
Proof.
  intros g off wh disp pos d st Q ms r s' b pid n HP HL HR HF Hlk HFREE. unfold GzSeekPS.gzseek64_z.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS _ ZHooksD.G0
                  (fun hk => GzSeekM.gzseek64_m hk g off wh) d (pos, GzSeekM.gz_seek_copy g pos) _ st Q ms
                  (seek_copy_msg_run ZHooksD.G0 g off wh disp pos d r s' b HP HL HR HF))).
  cbn [ZHooksS.gs_log ZHooksS.gs_with rev app].
  apply (ZliftReplayZF.zliftS_replay_ZF raw_malloc raw_free psegsUS b [] _ _ d pid n st Q ms Hlk).
  apply ZcLift.implMD_assoc_l. apply GzRewindCaseU.implMD_liftP_bind.
  eapply implM_mono; [exact HFREE|]. intros [] s1 ms1 H1. cbv beta.
  apply ZcLift.implMD_assoc_l. apply ZcLift.implMD_modify_l. cbn [ZHooksD.replayD].
  apply ZcLift.implMD_modify_l. apply implM_ret. exact H1.
Qed.
