(*         (Part D, the inflate DU lift's W case: model glue,           ;                       ): inflate's hooked call
   under the dsl's hooks (hooksD) when J6U's inflate_p asks for a window (snd = Some sz), the twin of       's
   ZiInflHmU.hm_noask: the leave's one zalloc is the hooks' only step, so the hooks' state after the call is the zalloc's
   (tick + 1, one log entry ZA (granted) or ZD (denied)), and the result is lv_fin over the hooks' answer. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inflate InflateIeqApi InflateHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateHmBridge HarnessFacts InflateIeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.   (* inf_loop *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiInflHmU.
Import ListNotations.

Module HB := InflateHmBridge.

(** updatewindow with no window yet, once its zalloc has answered *)
Lemma updatewindow_alloc : forall {St} (hooks : zhooks St) s src e cp st a st1,
  is_window_blk s = None -> zalloc hooks (shl32 1 (is_wbits s)) 1 st = Prog.MRet (a, st1) ->
  updatewindow hooks s src e cp st
  = Prog.MRet (match a with Some (b, g) => Some (HarnessFacts.uw_core (HarnessFacts.uw_fresh s b g) src e cp) | None => None end, st1).
Proof.
  intros St hooks s src e cp st a st1 W Z. unfold updatewindow. rewrite W.
  rewrite (HB.sbind_ret _ _ st (match a with Some (b, g) => Some (HarnessFacts.uw_fresh s b g) | None => None end) st1).
  - destruct a as [[b g]|]; [apply HarnessFacts.uw_core_run| reflexivity].
  - unfold sbind. rewrite Z. reflexivity.
Qed.

(** the hooked leave when it needs a window and has none: lv_fin over the zalloc's answer, the hooks' state the zalloc's *)
Lemma inf_leave_h_alloc : forall {St} (hooks : zhooks St) flush w st a st1,
  HB.lv_need flush w = true -> is_window_blk (fst (HB.lv_pre w)) = None ->
  zalloc hooks (shl32 1 (is_wbits (fst (HB.lv_pre w)))) 1 st = Prog.MRet (a, st1) ->
  inf_leave_h hooks flush w st = Prog.MRet (HB.lv_fin flush w (HB.lv_so flush w a), st1).
Proof.
  (*                (      G12,     speed fix; statement unchanged): through ZiInflHmU.zihm_leave_eq (the leave in the
     bridge's pieces), on the folded pieces only (Qed was 4.2 s u) *)
  intros St hooks flush w st a st1 N W Z.
  rewrite ZiInflHmU.zihm_leave_eq. unfold HB.lv_so. rewrite N, W. cbv beta iota.
  unfold sbind. cbv beta. rewrite (updatewindow_alloc hooks _ _ _ _ st a st1 W Z). cbn [Prog.mbind fst snd].
  destruct a as [[b g]|]; unfold sret, HB.lv_fin; reflexivity.
Qed.

(** hooksD's zalloc: the answer and the hooks' state after it *)
Definition hk_ans (garb : Z -> Z -> Z) (g : zghost) : option (Prog.blk * (Z -> Z)) :=
  if aef_bit (zg_sched32 g) (sched_ext (zg_cfg g)) (zg_tick g) then None else Some (Z.to_N (zg_tick g), garb (zg_tick g)).
Definition hk_after (req : Z -> Z -> Z) (items size : Z) (g : zghost) : zghost :=
  mkG (m32 (zg_tick g + 1)) (zg_sched32 g) (zg_cfg g)
      ((if aef_bit (zg_sched32 g) (sched_ext (zg_cfg g)) (zg_tick g) then ZD (zg_tick g)
        else ZA (Z.to_N (zg_tick g)) (req items size)) :: zg_log g).

Lemma hooksD_zalloc : forall req garb items size (g : zghost),
  zalloc (hooksD req garb) items size g = Prog.MRet (hk_ans garb g, hk_after req items size g).
Proof. intros req garb items size g. unfold hk_ans, hk_after, hooksD. cbn [zalloc]. destruct (aef_bit _ _ _); reflexivity. Qed.

Section Ask.
  Variables (req garb : Z -> Z -> Z).

  (** J6U's leave asks: the leave needs a window and has none (on the plain exit, so on any srel twin of it) *)
  Lemma ask_some : forall ans flush w sz,
    snd (HarnessFacts.inf_leave_p ans flush w) = Some sz ->
    HarnessFacts.leave_need flush (w_s (RESTORE w)) (w_c (RESTORE w)) (w_r (RESTORE w)) = true
    /\ is_window_blk (w_s (RESTORE w)) = None /\ sz = mul32 (shl32 1 (is_wbits (w_s (RESTORE w)))) 1.
  Proof.
    intros ans flush w sz H. unfold HarnessFacts.inf_leave_p in H. cbv zeta in H.
    destruct (HarnessFacts.leave_need _ _ _ _); [| cbn in H; discriminate H].
    destruct (is_window_blk (w_s (RESTORE w))) as [bw|]; [cbn in H; discriminate H|].
    split; [reflexivity| split; [reflexivity|]]. destruct ans as [[b g]|]; cbn in H; injection H as <-; reflexivity.
  Qed.

  (** THE ASKING CALL under hooksD: the loop's plain exit wp and hooked exit wh (srel), the hooks' one zalloc, and the
      call's result lv_fin over its answer *)
  Lemma hm_ask : forall iv s zc flush hd (g : zghost) ans sz,
    HB.RG (snd (inf_loop iv flush (HB.went s zc))) ->
    snd (HarnessFacts.inflate_p iv ans s zc flush) = Some sz ->
    exists wh wp hd1,
      inf_loop iv flush (HB.went s zc) = (SLeave, wp) /\ HB.srel wh wp
      /\ HarnessFacts.leave_need flush (w_s (RESTORE wp)) (w_c (RESTORE wp)) (w_r (RESTORE wp)) = true
      /\ is_window_blk (w_s (RESTORE wp)) = None /\ sz = mul32 (shl32 1 (is_wbits (w_s (RESTORE wp)))) 1
      /\ is_wbits (fst (HB.lv_pre wh)) = is_wbits (w_s (RESTORE wp))
      /\ inflate_hm iv (hooksD req garb) s zc flush hd g
         = Prog.MRet ((HB.lv_fin flush wh (HB.lv_so flush wh (hk_ans garb g)), hd1),
                      hk_after req (shl32 1 (is_wbits (w_s (RESTORE wp)))) 1 g).
  Proof.
    intros iv s zc flush hd g ans sz G Hask.
    destruct (inflateStateCheck s) eqn:Hc.
    { exfalso. unfold HarnessFacts.inflate_p in Hask. rewrite Hc in Hask. cbn in Hask. discriminate Hask. }
    rewrite (HB.inflate_hm_went iv (hooksD req garb) s zc flush hd Hc).
    pose proof (HB.hsim_loop iv flush (HB.went s zc) (HB.went s zc) hd (HB.srel_refl _)) as LR.
    rewrite (HB.inflate_p_went iv ans s zc flush Hc) in Hask.
    revert G Hask LR.
    destruct (inf_loop_h iv flush (HB.went s zc, hd)) as [stop1 [wh hd1]].
    destruct (inf_loop iv flush (HB.went s zc)) as [stop2 wp].
    intros G Hask [Est S]. cbn [fst snd] in Est, S, G. subst stop2. cbv beta iota in Hask |- *.
    destruct stop1 as [|rc]; [| cbn in Hask; discriminate Hask].
    destruct (ask_some ans flush wp sz Hask) as (NN & WN & Esz).
    destruct (HB.lv_pre_fields wh) as (_ & _ & Ewb & Ewbits & _).
    assert (SWB : is_window_blk (w_s (RESTORE wh)) = is_window_blk (w_s (RESTORE wp))
                  /\ is_wbits (w_s (RESTORE wh)) = is_wbits (w_s (RESTORE wp))).
    { destruct S as [-> | (l & -> & _ & _)]; [split; reflexivity|]. unfold HB.wl, RESTORE. destruct wp; split; reflexivity. }
    assert (NH : HB.lv_need flush wh = true).
    { destruct S as [-> | (l & -> & _ & _)]; [| rewrite HB.lv_need_len]; rewrite (HB.lv_need_eq flush wp G); exact NN. }
    assert (WH : is_window_blk (fst (HB.lv_pre wh)) = None) by (rewrite Ewb, (proj1 SWB); exact WN).
    pose proof (hooksD_zalloc req garb (shl32 1 (is_wbits (fst (HB.lv_pre wh)))) 1 g) as Z.
    exists wh, wp, hd1. split; [reflexivity|]. split; [exact S|]. split; [exact NN|]. split; [exact WN|].
    split; [exact Esz|]. split; [rewrite Ewbits; exact (proj2 SWB)|].
    unfold sbind. rewrite (inf_leave_h_alloc (hooksD req garb) flush wh g _ _ NH WH Z). cbn [Prog.mbind]. unfold sret.
    rewrite Ewbits, (proj2 SWB). reflexivity.
  Qed.

  (** granted: the result against inflate_p at the hooks' answer (the bridge's ruled brel) *)
  Lemma hm_ask_grant : forall iv s zc flush hd (g : zghost) ans sz,
    HB.RG (snd (inf_loop iv flush (HB.went s zc))) ->
    snd (HarnessFacts.inflate_p iv ans s zc flush) = Some sz ->
    aef_bit (zg_sched32 g) (sched_ext (zg_cfg g)) (zg_tick g) = false ->
    exists x items, sz = mul32 items 1 /\ 0 <= items < 2 ^ 32
      /\ inflate_hm iv (hooksD req garb) s zc flush hd g = Prog.MRet (x, hk_after req items 1 g)
      /\ HB.brel (fst x) (fst (HarnessFacts.inflate_p iv (Some (Z.to_N (zg_tick g), garb (zg_tick g))) s zc flush))
      /\ HB.htie (fst x) (fst (HarnessFacts.inflate_p iv (Some (Z.to_N (zg_tick g), garb (zg_tick g))) s zc flush)).   (* F1 *)
  Proof.
    intros iv s zc flush hd g ans sz G Hask AEB.
    destruct (hm_ask iv s zc flush hd g ans sz G Hask) as (wh & wp & hd1 & EL & S & NN & WN & Esz & Ewbits & E).
    eexists. exists (shl32 1 (is_wbits (w_s (RESTORE wp)))). split; [exact Esz|].
    split; [unfold shl32; apply wrap32_range|]. split; [exact E|]. cbn [fst].
    assert (Hc : inflateStateCheck s = false).
    { destruct (inflateStateCheck s) eqn:Hc; [| reflexivity]. exfalso. unfold HarnessFacts.inflate_p in Hask.
      rewrite Hc in Hask. cbn in Hask. discriminate Hask. }
    rewrite (HB.inflate_p_went iv _ s zc flush Hc), EL. cbv beta iota.
    rewrite EL in G. cbn [snd] in G.
    unfold hk_ans. rewrite AEB.
    set (a := Some (Z.to_N (zg_tick g), garb (zg_tick g))).
    assert (NN' : HB.lv_so flush wp a <> None).
    { unfold HB.lv_so. rewrite (HB.lv_need_eq flush wp G), NN.
      destruct (HB.lv_pre_fields wp) as (_ & _ & Ewb & _). rewrite Ewb, WN. subst a. discriminate. }
    destruct S as [-> | (l & -> & D & L)].
    - rewrite <- (HB.leave_same flush wp a G NN'). split; [apply HB.brel_refl| apply HB.htie_refl].
    - rewrite (HB.lv_so_len flush wp l a). destruct (HB.lv_so flush wp a) as [s'|] eqn:SO; [| exfalso; exact (NN' eq_refl)].
      cbn [option_map]. rewrite HB.lv_fin_len_some. rewrite <- (HB.leave_same flush wp a G) by (rewrite SO; discriminate).
      rewrite SO. change (HB.lv_fin flush wp (Some s')) with (s', snd (HB.lv_fin flush wp (Some s'))).
      split; [apply HB.brel_len; right; split; [apply HB.dead_live; rewrite (HB.lv_so_mode _ _ _ _ SO); exact (proj1 D)| exact L]|].
      apply HB.htie_len. right. rewrite (HB.lv_so_mode _ _ _ _ SO), (HB.lv_so_head _ _ _ _ SO). exact (proj2 D).   (* F1 *)
  Qed.

  (** denied: the hooked result is the MEM return over the leave's updated state and stream (lv_pre), as J6U's
      ICallN6.inflate_fl_denied concludes *)
  Lemma hm_ask_den : forall iv s zc flush hd (g : zghost) ans sz,
    HB.RG (snd (inf_loop iv flush (HB.went s zc))) ->
    snd (HarnessFacts.inflate_p iv ans s zc flush) = Some sz ->
    aef_bit (zg_sched32 g) (sched_ext (zg_cfg g)) (zg_tick g) = true ->
    exists wh wp hd1 items, sz = mul32 items 1 /\ 0 <= items < 2 ^ 32
      /\ inf_loop iv flush (HB.went s zc) = (SLeave, wp) /\ HB.srel wh wp
      /\ inflate_hm iv (hooksD req garb) s zc flush hd g
         = Prog.MRet (((iset_mode (fst (HB.lv_pre wh)) MEM, zret_of_icall (snd (HB.lv_pre wh)) Z_MEM_ERROR), hd1),
                      hk_after req items 1 g).
  Proof.
    intros iv s zc flush hd g ans sz G Hask AEB.
    destruct (hm_ask iv s zc flush hd g ans sz G Hask) as (wh & wp & hd1 & EL & S & NN & WN & Esz & Ewbits & E).
    exists wh, wp, hd1, (shl32 1 (is_wbits (w_s (RESTORE wp)))).
    split; [exact Esz|]. split; [unfold shl32; apply wrap32_range|]. split; [exact EL|]. split; [exact S|].
    rewrite E. unfold hk_ans. rewrite AEB.
    rewrite EL in G. cbn [snd] in G.
    assert (NH : HB.lv_need flush wh = true).
    { destruct S as [-> | (l & -> & _ & _)]; [| rewrite HB.lv_need_len]; rewrite (HB.lv_need_eq flush wp G); exact NN. }
    assert (SN : HB.lv_so flush wh None = None).
    { unfold HB.lv_so. rewrite NH.
      destruct (is_window_blk (fst (HB.lv_pre wh))) eqn:EW; [| reflexivity].
      exfalso. destruct (HB.lv_pre_fields wh) as (_ & _ & Ewb & _). rewrite Ewb in EW.
      assert (X : is_window_blk (w_s (RESTORE wh)) = is_window_blk (w_s (RESTORE wp))).
      { destruct S as [-> | (l & -> & _ & _)]; [reflexivity|]. unfold HB.wl, RESTORE. destruct wp; reflexivity. }
      rewrite X, WN in EW. discriminate EW. }
    rewrite SN. reflexivity.
  Qed.
End Ask.
