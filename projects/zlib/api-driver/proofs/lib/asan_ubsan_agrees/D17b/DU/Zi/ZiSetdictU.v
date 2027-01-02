(*         (Part D, ZI_SD,           ): the model side of ZI_SD, the run of Inflate.inflateSetDictionary_m under
   hooksD (any request size and garbage oracle), by case: [isd_run_se] (stream error), [isd_run_bad] (data error),
   [isd_run_win] (the window present), [isd_run_den] / [isd_run_grant] (the window's zalloc refused / granted).
   The machine walk and the theorem are in ZiSetdictUProof. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inflate InflateIeq InflateIeqKit InflateIeqApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ModelRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiSetdictKit.

(* ===================================================================== *)
(** ** the model run, case by case (hooksD, any oracle) *)
(* ===================================================================== *)
Definition isd_pass (s : inflate_state) (dc : list Z) : Prop :=
  inflateStateCheck s = false /\ (is_wrap s = 0 \/ is_mode s = DICT) /\ (is_mode s = DICT -> iadler32_upd iadler32_init dc = is_check s).

Lemma isd_run_se : forall (req garb : Z -> Z -> Z) s zc dc (g : zghost),
  inflateStateCheck s = false -> is_wrap s <> 0 -> is_mode s <> DICT ->
  inflateSetDictionary_m (hooksD req garb) s zc dc g = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Prog.MRet ((s, zret0 (zc_strm zc) Z_STREAM_ERROR), g).
Proof.
  intros req garb s zc dc g C W M. unfold inflateSetDictionary_m. rewrite C.
  replace (negb (is_wrap s =? 0) && negb (is_mode s =? DICT)) with true; [reflexivity|].
  symmetry. apply andb_true_intro. split; apply negb_true_iff, Z.eqb_neq; assumption.
Qed.

Lemma isd_run_bad : forall (req garb : Z -> Z -> Z) s zc dc (g : zghost),
  inflateStateCheck s = false -> is_mode s = DICT -> iadler32_upd iadler32_init dc <> is_check s ->
  inflateSetDictionary_m (hooksD req garb) s zc dc g = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Prog.MRet ((s, zret0 (zc_strm zc) Z_DATA_ERROR), g).
Proof.
  intros req garb s zc dc g C M A. unfold inflateSetDictionary_m. rewrite C, M, Z.eqb_refl. cbn [negb andb].
  rewrite andb_false_r. replace (iadler32_upd iadler32_init dc =? is_check s) with false by (symmetry; apply Z.eqb_neq; exact A).
  reflexivity.
Qed.

Lemma isd_cond : forall s dc, isd_pass s dc ->
  (negb (is_wrap s =? 0) && negb (is_mode s =? DICT)) = false
  /\ (if is_mode s =? DICT then negb (iadler32_upd iadler32_init dc =? is_check s) else false) = false.
Proof.
  intros s dc (C & WD & CK). split.
  - destruct WD as [W0|MD]; [rewrite W0; reflexivity| rewrite MD, Z.eqb_refl; apply andb_false_r].
  - destruct (Z.eqb_spec (is_mode s) DICT) as [MD|ND]; [| reflexivity].
    rewrite (CK MD), Z.eqb_refl. reflexivity.
Qed.

Lemma isd_run_win : forall (req garb : Z -> Z -> Z) s zc dc (g : zghost) wb,
  isd_pass s dc -> is_window_blk s = Some wb ->
  inflateSetDictionary_m (hooksD req garb) s zc dc g
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Prog.MRet ((iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) s) 1, zret0 (zc_strm zc) Z_OK), g).
Proof.
  intros req garb s zc dc g wb P WB. pose proof (isd_cond s dc P) as [E1 E2]. destruct P as (C & _ & _).
  unfold inflateSetDictionary_m. rewrite C, E1. cbv zeta. rewrite E2.
  rewrite (updatewindow_eq (hooksD req garb)). unfold sbind, UWalloc. rewrite WB. cbn [sret Prog.mbind fst snd].
  rewrite ZiSetdictKit.UWK_res. reflexivity.
Qed.

Lemma isd_run_den : forall (req garb : Z -> Z -> Z) s zc dc (g : zghost),
  isd_pass s dc -> is_window_blk s = None -> aef_bit (zg_sched32 g) (sched_ext (zg_cfg g)) (zg_tick g) = true ->
  inflateSetDictionary_m (hooksD req garb) s zc dc g
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Prog.MRet ((iset_mode s MEM, zret0 (zc_strm zc) Z_MEM_ERROR),
          mkG (m32 (zg_tick g + 1)) (zg_sched32 g) (zg_cfg g) (ZD (zg_tick g) :: zg_log g)).
Proof.
  intros req garb s zc dc g P WB AB. pose proof (isd_cond s dc P) as [E1 E2]. destruct P as (C & _ & _).
  unfold inflateSetDictionary_m. rewrite C, E1. cbv zeta. rewrite E2.
  rewrite (updatewindow_eq (hooksD req garb)). unfold sbind, UWalloc. rewrite WB.
  cbn [zalloc hooksD Prog.mbind fst snd]. unfold sbind. cbv beta. cbn [Prog.mbind fst snd]. rewrite AB. reflexivity.
Qed.

Lemma isd_run_grant : forall (req garb : Z -> Z -> Z) s zc dc (g : zghost),
  isd_pass s dc -> is_window_blk s = None -> aef_bit (zg_sched32 g) (sched_ext (zg_cfg g)) (zg_tick g) = false ->
  inflateSetDictionary_m (hooksD req garb) s zc dc g
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Prog.MRet ((iset_havedict (ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc)
                            (iset_window (iset_window_blk s (Some (Z.to_N (zg_tick g))))
                                         (iarr_u8_of (garb (zg_tick g)) 0 (shl32 1 (is_wbits s))))) 1,
           zret0 (zc_strm zc) Z_OK),
          mkG (m32 (zg_tick g + 1)) (zg_sched32 g) (zg_cfg g) (ZA (Z.to_N (zg_tick g)) (req (shl32 1 (is_wbits s)) 1) :: zg_log g)).
Proof.
  intros req garb s zc dc g P WB AB. pose proof (isd_cond s dc P) as [E1 E2]. destruct P as (C & _ & _).
  unfold inflateSetDictionary_m. rewrite C, E1. cbv zeta. rewrite E2.
  rewrite (updatewindow_eq (hooksD req garb)). unfold sbind, UWalloc. rewrite WB.
  cbn [zalloc hooksD Prog.mbind fst snd]. unfold sbind. cbv beta. cbn [Prog.mbind fst snd]. rewrite AB. cbn [sret Prog.mbind fst snd].
  rewrite ZiSetdictKit.UWK_res. reflexivity.
Qed.
