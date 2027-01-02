(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate Uncompr GzHeader
     InflateHead HarnessFacts InflateLeave DeflateState Deflate.
Import -(notations) ZIface InflateState Inftrees InflateFast InflateArms Inflate Uncompr GzHeader InflateHead HarnessFacts InflateLeave DeflateState Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZLogFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLogCompress. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLogUncompress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksSFacts.                             
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.                                                    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZInfKeep.                               
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

                                                                                               
Lemma zlu2_call_log : forall b0 s zc (t sc : Z) (cf : list Z) a1 g1,
  JST b0 s ->
  InflateHead.inflate_hm ivar_16 (hooksD req_zc G0) s zc Z_NO_FLUSH gz_header_zero (mkG t sc cf []) = Prog.MRet (a1, g1) ->
  (zg_log g1 = [] /\ zg_tick g1 = t)
  \/ (is_window_blk s = None /\ zg_tick g1 = ticks 1 t
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny (zg_log g1) = DslState.aef_bit sc (sched_ext cf) t).
Proof.
  intros b0 s zc t sc cf a1 g1 J E.
  destruct (inflate_h0_post t sc cf s zc Z_NO_FLUSH 0 [] b0 J) as (s' & zr & i' & L' & E0 & _ & W).
  change (gh t sc cf 0 []) with (mkG t sc cf []) in E0.
  unfold inflate_h0 in E0. rewrite (sbind_run _ _ _ _ _ E) in E0. unfold sret in E0.
  injection E0 as _ EG. subst g1.
  destruct W as [(-> & -> & _)|(WN & -> & -> & _ & _)].
  - left. split; reflexivity.
  - right. split; [exact WN|]. split; [reflexivity|].
    cbn [zg_log gh zg_tick]. unfold ev, den, tk. cbn [ticks].
    destruct (DslState.aef_bit sc (sched_ext cf) t); reflexivity.
Qed.

                                                                                                                      
                                  
Definition u2cell (e0 : word) (t0 sc : Z) (cf : list Z) (n : Z) : word :=
  if (n =? t0 + 2) && DslState.aef_bit sc (sched_ext cf) (t0 + 1) then Z_to_bv 64 12 else e0.

                                                                                                   
Lemma zlu2_cell_step : forall (e0 : word) (t0 sc : Z) (cf : list Z) (tA : Z) b0 s zc a1 g1,
  0 <= t0 -> t0 + 5 < 2^31 -> t0 + 1 <= tA <= t0 + 2 -> (is_window_blk s = None -> tA = t0 + 1) -> JST b0 s ->
  InflateHead.inflate_hm ivar_16 (hooksD req_zc G0) s zc Z_NO_FLUSH gz_header_zero (mkG tA sc cf []) = Prog.MRet (a1, g1) ->
  (if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny (zg_log g1) then Z_to_bv 64 12 else u2cell e0 t0 sc cf tA) = u2cell e0 t0 sc cf (zg_tick g1).
Proof.
  intros e0 t0 sc cf tA b0 s zc a1 g1 T0 T5 TA TW J E.
  destruct (zlu2_call_log b0 s zc tA sc cf a1 g1 J E) as [(-> & ->)|(WN & -> & HD)].
  - reflexivity.
  - rewrite HD. pose proof (TW WN) as ->. cbn [ticks].
    rewrite DslBytes.m32_mod, Z.mod_small by (unfold DslBytes.two32; lia).
    unfold u2cell. replace (t0 + 1 =? t0 + 2) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (t0 + 1 + 1 =? t0 + 2) with true by (symmetry; apply Z.eqb_eq; lia).
    destruct (DslState.aef_bit sc (sched_ext cf) (t0 + 1)); reflexivity.
Qed.

                                          
Lemma zlu2_den_frees : forall l, frees_only l -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny l = false.
Proof.
  intros l H. induction H as [|e l He _ IH]; [reflexivity|].
  destruct e; cbn in He |- *; [contradiction| contradiction| exact IH].
Qed.

                                                                                                                       
                                                  
Lemma zlu2_mret_snd : forall {X} (x x' : X) (g g' : zghost), Prog.MRet (x, g) = Prog.MRet (x', g') -> g = g'.
Proof. intros X x x' g g' E. injection E as _ E2. exact E2. Qed.

                                                                                                                
Lemma zlu2_init_den : forall (t sc : Z) (cf : list Z) zc a1 g1,
  inflateInit2_m ivar_16 (hooksD req_zc G0) zc DEF_WBITS (mkG t sc cf []) = Prog.MRet (a1, g1) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny (zg_log g1) = den t sc cf 0.
Proof.
  intros t sc cf zc a1 g1 E. change (mkG t sc cf []) with (gh t sc cf 0 []) in E.
  rewrite (inflateInit2_gh t sc cf 0 [] zc) in E. apply zlu2_mret_snd in E. subst g1.
  cbn [zg_log gh]. unfold ev. destruct (den t sc cf 0); reflexivity.
Qed.

Lemma zlu2_init_fail : forall (t sc : Z) (cf : list Z) zc r g1,
  inflateInit2_m ivar_16 (hooksD req_zc G0) zc DEF_WBITS (mkG t sc cf []) = Prog.MRet ((None, r), g1) ->
  den t sc cf 0 = true.
Proof.
  intros t sc cf zc r g1 E. change (mkG t sc cf []) with (gh t sc cf 0 []) in E.
  rewrite (inflateInit2_gh t sc cf 0 [] zc) in E.
  destruct (ZLogCompress.gr t sc cf 0) as [[b g]|] eqn:G.
  - destruct (iinit_state ivar_16 g b (zs_set_msg MSG_NULL (zc_strm zc))). discriminate E.
  - exact (GR_none t sc cf 0 G).
Qed.

                                                                                                                          
                                                                                         
Lemma zlu2_whole_den : forall (t sc : Z) (cf : list Z) dl inb n a gR,
  0 <= t -> t + 2 < 2^32 ->
  InflateHead.uncompress2_hm ivar_16 (hooksD req_zc G0) dl inb n (mkG t sc cf []) = Prog.MRet (a, gR) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny (zg_log gR) = den t sc cf 0 || ((zg_tick gR =? ticks 2 t) && den t sc cf 1).
Proof.
  intros t sc cf dl inb n a gR T0 T2 E.
  change (mkG t sc cf []) with (gh t sc cf 0 []) in E.
  unfold InflateHead.uncompress2_hm in E. rewrite (sbind_run _ _ (gh t sc cf 0 []) _ _ (inflateInit2_gh t sc cf 0 [] _)) in E.
  destruct (ZLogCompress.gr t sc cf 0) as [[b g]|] eqn:G0'.
  2: { cbv beta iota in E. unfold sret in E. apply zlu2_mret_snd in E. subst gR. pose proof (GR_none t sc cf 0 G0') as D0.
       cbn [zg_log gh]. unfold ev. rewrite D0. reflexivity. }
  destruct (GR_some t sc cf _ _ _ G0') as [D0 ->].
  destruct (iinit_state ivar_16 g (Z.to_N (tk t 0)) (zs_set_msg MSG_NULL (zc_strm (mkZCall [] 0 zstrm0)))) as [s0 z0] eqn:EI.
  pose proof (iinit_JST g (Z.to_N (tk t 0)) (zs_set_msg MSG_NULL (zc_strm (mkZCall [] 0 zstrm0)))) as [J0 W0].
  rewrite EI in J0, W0. cbn [fst] in J0, W0.
  cbv beta iota in E.
  match type of E with context [uncompress2_hloop ivar_16 _ inb ?fuel ?x0] =>
    destruct (hloop_post t sc cf (Z.to_nat fuel) inb fuel x0 1%nat [ev t sc cf 0 RSI] (Z.to_N (tk t 0)) 1%nat [ev t sc cf 0 RSI]
                eq_refl J0 (or_introl (conj W0 (conj eq_refl eq_refl)))) as (x' & i' & L' & EL & J' & ST') end.
  rewrite (sbind_run _ _ (gh t sc cf 1 [ev t sc cf 0 RSI]) _ _ EL) in E. cbv beta iota zeta in E.
  match type of E with context [inflateEnd_m (hooksD req_zc G0) (u2_s x') ?zc] =>
    destruct (inflateEnd_log req_zc G0 (u2_s x') zc (gh t sc cf i' L')) as [r ER] end.
  assert (CK : inflateStateCheck (u2_s x') = false) by (apply (proj1 (ZInfKeep.gmode_check _)); destruct J' as (_ & _ & _ & D); exact D).
  rewrite CK in ER. rewrite (sbind_run _ _ (gh t sc cf i' L') _ _ ER) in E. unfold sret in E. apply zlu2_mret_snd in E. subst gR.
  cbn [zg_log zg_tick gh]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.has_deny_app, (zlu2_den_frees _ (iend_frees_only _)). cbn [orb].
  assert (TK1 : tk t 1 = t + 1) by (unfold tk; cbn [ticks]; rewrite DslBytes.m32_mod, Z.mod_small by (unfold DslBytes.two32; lia); reflexivity).
  assert (TK2 : ticks 2 t = t + 2).
  { cbn [ticks]. rewrite !DslBytes.m32_mod. rewrite (Z.mod_small (t + 1)) by (unfold DslBytes.two32; lia).
    rewrite Z.mod_small by (unfold DslBytes.two32; lia). lia. }
  destruct ST' as [(WA & -> & ->)|[(WB & DB & -> & ->)|(WC & DC & -> & ->)]].
  - unfold ev. rewrite D0. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny orb]. rewrite TK1, TK2.
    replace (t + 1 =? t + 2) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
  - unfold ev. rewrite D0, DB. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny orb andb]. destruct (_ =? _); reflexivity.
  - unfold ev at 1. rewrite DC. unfold tk. rewrite D0. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny orb]. rewrite Z.eqb_refl. reflexivity.
Qed.

                                                                                                          
Lemma zlu2_tick_post : forall {St ptr T H A} segs (dmalloc : Z -> Monad.M St (option ptr)) (dfree : ptr -> Monad.M St unit)
    (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) (d : dstate ptr T H) a g s Q ms,
  m (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
  implM segs (zliftD dmalloc dfree req garb m d) s (fun r s' ms' => d_alloc_n (snd r) = zg_tick g -> Q r s' ms') ms ->
  implM segs (zliftD dmalloc dfree req garb m d) s Q ms.
Proof.
  intros St ptr T H A segs dmalloc dfree req garb m d a g s Q ms E HQ.
  apply (proj1 (ZcLift.zliftD_unfold segs dmalloc dfree req garb m d a g s _ ms E)) in HQ.
  apply (proj2 (ZcLift.zliftD_unfold segs dmalloc dfree req garb m d a g s Q ms E)).
  eapply (ZcLift.implMD_bind_contP segs (fun _ _ => True)); [intros s0; exact (ZcLift.leaves_true _)| exact HQ|].
  intros u d' s' ms' _ H1.
  apply ZcLift.implMD_modify_l. apply ZcLift.implMD_modify_r in H1.
  unfold implM, retD, mret in *. cbn in H1 |- *.
  eapply evt_mono; [exact H1|]. intros ms0 HQ0. apply HQ0. destruct d'; reflexivity.
Qed.

                                                                                    
Lemma zlu2_zlogD_sdb : forall {ptr A} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) (d : dstate ptr zt zobj) bs,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog req garb m (sd_blocks d bs) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog req garb m d.
Proof. intros ptr A req garb m d bs. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog. destruct d; reflexivity. Qed.

                                                                                                                     
Lemma zlu2_exit_cell : forall (errv : word) (t sc : Z) (cf : list Z) (n : Z) (b0 : bool),
  0 <= t -> t + 2 < 2^32 ->
  u2cell (if b0 then Z_to_bv 64 12 else errv) t sc cf n
  = (if b0 || ((n =? ticks 2 t) && den t sc cf 1) then Z_to_bv 64 12 else errv).
Proof.
  intros errv t sc cf n b0 T0 T2.
  assert (TK2 : ticks 2 t = t + 2).
  { cbn [ticks]. rewrite !DslBytes.m32_mod. rewrite (Z.mod_small (t + 1)) by (unfold DslBytes.two32; lia).
    rewrite Z.mod_small by (unfold DslBytes.two32; lia). lia. }
  assert (D1 : den t sc cf 1 = DslState.aef_bit sc (sched_ext cf) (t + 1)).
  { unfold den, tk. cbn [ticks]. rewrite DslBytes.m32_mod, Z.mod_small by (unfold DslBytes.two32; lia). reflexivity. }
  unfold u2cell. rewrite TK2, D1.
  destruct b0; destruct ((n =? t + 2) && DslState.aef_bit sc (sched_ext cf) (t + 1)); reflexivity.
Qed.
