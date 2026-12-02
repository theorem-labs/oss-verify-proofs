(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_infwWm.v (b5 (                ), seat of             ,           ), handed in in
                         NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* g-residue (inflate() G6 cases G / D, the model side,           ): the top's zliftD goal brought to the UWC socket's
   form (A_infwUwc.uwc_stmtA): `bindD (zliftD .. (fun hk => updatewindow hk sJ srcJ eJ copyJ)) (fun so => retD (kfWA ..
   so))`, sJ etc. the machine's (J6A) state at updatewindow's entry.
   - zliftD_ext0A: zliftD reads its program at one point only, the hooks' start g0 = mkG alloc_n sched cfg [] of the
     current D-state (      's zliftD_extA asks every point);
   - infw_W_splitA: a program equal at g0 to [updatewindow sJ .. >>= sret . kf] lifts as the socket's goal, by
           's A_uwGDm.zliftD_split_pureA;
   - kfWA: the hooked call's result for each hook answer, U's ZiInflHmWU.hm_ask form (lv_fin over lv_so) at the answer
     the hooks give at tick alloc_n; infw_W_modelA: inflate_hm under hooksD at g0 is updatewindow at sJ followed by
     kfWA, when sJ's window is unset and its zalloc asks what the model's call asks (U's hm_ask). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ZLiftSplitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateState Inflate InflateArms InflateHead HarnessFacts
  InflateHmBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiInflHmWU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwGDm.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad ZHooksD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation inflate_state := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state.
Module HB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHmBridge.
Module HW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiInflHmWU.

(** the hooks' start zliftD runs its program from *)
Definition g0A (d : DS) : zghost := mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [].

(** the hooked call's result at each hook answer (U's hm_ask: lv_fin over lv_so); the grant's answer is the hooks'
    at tick t *)
Definition kfWA (flush : Z) (wh : InflateState.iw) (hd1 : GzHeader.gz_header) (t : Z) (garb : Z -> Z -> Z)
    (so : option inflate_state) : (inflate_state * ZRet) * GzHeader.gz_header :=
  match so with
  | None => (HB.lv_fin flush wh (HB.lv_so flush wh None), hd1)
  | Some _ => (HB.lv_fin flush wh (HB.lv_so flush wh (Some (Z.to_N t, garb t))), hd1)
  end.

Section ZLW.
  Context {rc : runConstT}.
  Variable dmalloc : Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PStateA (option aptrA).
  Variable dfree : aptrA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PStateA unit.
  #[local] Abbreviation ZL := (ZHooksD.zliftD dmalloc dfree (T:=zt) (H:=zobj)).

  (** zliftD reads its program at the hooks' start only *)
  Lemma zliftD_ext0A : forall {A} (req garb : Z -> Z -> Z) (m m' : zhooks zghost -> SM zghost A) (d : DS) RNG s Q ms,
    m (hooksD req garb) (g0A d) = m' (hooksD req garb) (g0A d) ->
    implMDA RNG (ZL req garb m' d) s Q ms -> implMDA RNG (ZL req garb m d) s Q ms.
  Proof.
    intros A req garb m m' d RNG s Q ms E H. unfold ZHooksD.zliftD in *.
    rewrite ZLiftSplitA.bindD_getD_A in *. cbv beta in *. unfold g0A in E. rewrite E. exact H.
  Qed.

  (** a program equal at the hooks' start to updatewindow at s (window unset) followed by a value: the socket's goal *)
  Lemma infw_W_splitA : forall {C} (req garb : Z -> Z -> Z) (P : zhooks zghost -> SM zghost C) s src e copy
      (kf : option inflate_state -> C) (d : DS) RNG st Q ms,
    InflateState.is_window_blk s = None ->
    P (hooksD req garb) (g0A d)
    = sbind (Inflate.updatewindow (hooksD req garb) s src e copy) (fun so => sret (kf so)) (g0A d) ->
    implMDA RNG (bindD (ZL req garb (fun hk => Inflate.updatewindow hk s src e copy)) (fun so => retD (kf so)) d)
      st Q ms ->
    implMDA RNG (ZL req garb P d) st Q ms.
  Proof.
    intros C req garb P s src e copy kf d RNG st Q ms Hw E H.
    apply (zliftD_ext0A req garb P
             (fun hk => sbind (Inflate.updatewindow hk s src e copy) (fun b => (fun so (_ : zhooks zghost) => sret (kf so)) b hk))
             d RNG st Q ms E).
    apply (A_uwGDm.zliftD_split_pureA dmalloc dfree req garb (fun hk => Inflate.updatewindow hk s src e copy)
             (fun so _ => sret (kf so)) kf).
    - intros t sc cf b g E1. cbv beta in E1.
      rewrite (A_uwGDm.uw_unset_hdA req garb s src e copy _ Hw) in E1.
      unfold sbind in E1. rewrite (HW.hooksD_zalloc req garb) in E1. cbn [Prog.mbind fst snd] in E1. unfold sret in E1.
      injection E1 as _ <-. unfold HW.hk_after. split; reflexivity.
    - intros b st0. reflexivity.
    - exact H.
  Qed.
End ZLW.

(** U's ZiInflHmWU.hm_ask with the hooked leave's state chosen once for every hooks' state g (the hooked loop reads no
    hook): the result is lv_fin over the hooks' answer at g *)
Lemma hm_ask_allA : forall (req garb : Z -> Z -> Z) iv s zc flush hd ans sz,
  HB.RG (snd (InflateArms.inf_loop iv flush (HB.went s zc))) ->
  snd (HarnessFacts.inflate_p iv ans s zc flush) = Some sz ->
  exists wh wp hd1,
    InflateArms.inf_loop iv flush (HB.went s zc) = (InflateArms.SLeave, wp) /\ HB.srel wh wp
    /\ HarnessFacts.leave_need flush (InflateState.w_s (InflateState.RESTORE wp)) (InflateState.w_c (InflateState.RESTORE wp))
         (InflateState.w_r (InflateState.RESTORE wp)) = true
    /\ InflateState.is_window_blk (InflateState.w_s (InflateState.RESTORE wp)) = None
    /\ sz = mul32 (shl32 1 (InflateState.is_wbits (InflateState.w_s (InflateState.RESTORE wp)))) 1
    /\ (forall g, InflateHead.inflate_hm iv (hooksD req garb) s zc flush hd g
                  = Prog.MRet ((HB.lv_fin flush wh (HB.lv_so flush wh (HW.hk_ans garb g)), hd1),
                               HW.hk_after req (shl32 1 (InflateState.is_wbits (InflateState.w_s (InflateState.RESTORE wp))))
                                 1 g)).
Proof.
  intros req garb iv s zc flush hd ans sz G Hask.
  destruct (Inflate.inflateStateCheck s) eqn:Hc.
  { exfalso. unfold HarnessFacts.inflate_p in Hask. rewrite Hc in Hask. cbn in Hask. discriminate Hask. }
  pose proof (HB.hsim_loop iv flush (HB.went s zc) (HB.went s zc) hd (HB.srel_refl _)) as LR.
  rewrite (HB.inflate_p_went iv ans s zc flush Hc) in Hask.
  pose proof (HB.inflate_hm_went iv (hooksD req garb) s zc flush hd Hc) as EHM.
  revert G Hask LR EHM.
  destruct (InflateHead.inf_loop_h iv flush (HB.went s zc, hd)) as [stop1 [wh hd1]].
  destruct (InflateArms.inf_loop iv flush (HB.went s zc)) as [stop2 wp].
  intros G Hask [Est S] EHM. cbn [fst snd] in Est, S, G. subst stop2. cbv beta iota in Hask, EHM.
  destruct stop1 as [|rc]; [| cbn in Hask; discriminate Hask].
  destruct (HW.ask_some ans flush wp sz Hask) as (NN & WN & Esz).
  destruct (HB.lv_pre_fields wh) as (_ & _ & Ewb & Ewbits & _).
  assert (SWB : InflateState.is_window_blk (InflateState.w_s (InflateState.RESTORE wh))
                = InflateState.is_window_blk (InflateState.w_s (InflateState.RESTORE wp))
                /\ InflateState.is_wbits (InflateState.w_s (InflateState.RESTORE wh))
                   = InflateState.is_wbits (InflateState.w_s (InflateState.RESTORE wp))).
  { destruct S as [-> | (l & -> & _ & _)]; [split; reflexivity|]. unfold HB.wl, InflateState.RESTORE.
    destruct wp; split; reflexivity. }
  assert (NH : HB.lv_need flush wh = true).
  { destruct S as [-> | (l & -> & _ & _)]; [| rewrite HB.lv_need_len]; rewrite (HB.lv_need_eq flush wp G); exact NN. }
  assert (WH : InflateState.is_window_blk (fst (HB.lv_pre wh)) = None) by (rewrite Ewb, (proj1 SWB); exact WN).
  exists wh, wp, hd1. split; [reflexivity|]. split; [exact S|]. split; [exact NN|]. split; [exact WN|].
  split; [exact Esz|].
  intros g. rewrite EHM.
  pose proof (HW.hooksD_zalloc req garb (shl32 1 (InflateState.is_wbits (fst (HB.lv_pre wh)))) 1 g) as Z.
  unfold sbind. rewrite (HW.inf_leave_h_alloc (hooksD req garb) flush wh g _ _ NH WH Z). cbn [Prog.mbind]. unfold sret.
  rewrite Ewbits, (proj2 SWB). reflexivity.
Qed.

(** the model: inflate_hm under hooksD at the hooks' start, for a call that asks a window, is updatewindow at the
    machine's state sJ followed by kfWA (U's hm_ask; sJ's window unset and its request the call's). r1: the hooked
    result at every hooks' state g is exported too (hm_ask_allA), for the result's facts at either answer *)
Lemma infw_W_modelA : forall (req garb : Z -> Z -> Z) iv ist zc flush hd (d : DS) ans sz sJ srcJ eJ copyJ,
  HB.RG (snd (InflateArms.inf_loop iv flush (HB.went ist zc))) ->
  snd (HarnessFacts.inflate_p iv ans ist zc flush) = Some sz ->
  InflateState.is_window_blk sJ = None -> sz = mul32 (shl32 1 (InflateState.is_wbits sJ)) 1 ->
  exists wh wp hd1,
    InflateArms.inf_loop iv flush (HB.went ist zc) = (InflateArms.SLeave, wp) /\ HB.srel wh wp
    /\ HarnessFacts.leave_need flush (InflateState.w_s (InflateState.RESTORE wp)) (InflateState.w_c (InflateState.RESTORE wp))
         (InflateState.w_r (InflateState.RESTORE wp)) = true
    /\ InflateState.is_window_blk (InflateState.w_s (InflateState.RESTORE wp)) = None
    /\ (forall g, InflateHead.inflate_hm iv (hooksD req garb) ist zc flush hd g
                  = Prog.MRet ((HB.lv_fin flush wh (HB.lv_so flush wh (HW.hk_ans garb g)), hd1),
                               HW.hk_after req (shl32 1 (InflateState.is_wbits sJ)) 1 g))
    /\ InflateHead.inflate_hm iv (hooksD req garb) ist zc flush hd (g0A d)
       = sbind (Inflate.updatewindow (hooksD req garb) sJ srcJ eJ copyJ)
               (fun so => sret (kfWA flush wh hd1 (d_alloc_n d) garb so)) (g0A d).
Proof.
  intros req garb iv ist zc flush hd d ans sz sJ srcJ eJ copyJ G Hask Hw Esz.
  destruct (hm_ask_allA req garb iv ist zc flush hd ans sz G Hask)
    as (wh & wp & hd1 & EL & S & NN & WN & Esz' & EA).
  pose proof (EA (g0A d)) as E.
  (* the two requests are one: sz is both *)
  assert (Eshl : shl32 1 (InflateState.is_wbits (InflateState.w_s (InflateState.RESTORE wp)))
                 = shl32 1 (InflateState.is_wbits sJ)).
  { assert (M1 : forall x, mul32 (shl32 1 x) 1 = shl32 1 x).
    { intros x. unfold mul32. rewrite Z.mul_1_r. apply wrap32_id. unfold shl32. apply wrap32_range. }
    rewrite <- (M1 (InflateState.is_wbits sJ)), <- Esz, Esz'. symmetry. apply M1. }
  exists wh, wp, hd1. split; [exact EL|]. split; [exact S|]. split; [exact NN|]. split; [exact WN|].
  split; [intros g; rewrite (EA g), Eshl; reflexivity|].
  rewrite E. unfold sbind.
  rewrite (HW.updatewindow_alloc (hooksD req garb) sJ srcJ eJ copyJ (g0A d) (HW.hk_ans garb (g0A d))
             (HW.hk_after req (shl32 1 (InflateState.is_wbits sJ)) 1 (g0A d)) Hw (HW.hooksD_zalloc req garb _ _ _)).
  cbn [Prog.mbind fst snd]. unfold sret. rewrite Eshl.
  unfold kfWA, HW.hk_ans. cbn [zg_tick g0A].
  destruct (aef_bit _ _ _); reflexivity.
Qed.
