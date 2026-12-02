(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Arr Frame Cells RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require ABase AFake_iface.
Import ListNotations.
Local Open Scope Z_scope.

Section EntryKit.
Context {rc : runConstT}.

 
Definition entry_keepA (SPF : Z) (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablock) (a : Z) : Prop :=
  a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI
  \/ (SPF <= a < 2 ^ 47)
  \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.in_block LB a
  \/ exists a', ((SPF <= a' < 2 ^ 47) \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.in_fake LB a'
                  
                 \/ (0 <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI)) /\ a = shadow_of a'.

Definition entry_presA (SPF : Z) (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablock)
    (m m' : word -> option byte) : Prop :=
  forall a, 0 <= a < 2 ^ 64 -> entry_keepA SPF LB a -> m' (Z_to_bv 64 a) = m (Z_to_bv 64 a).

 
Definition lb_ablk (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablock) : Prop :=
  forall b, In b LB -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr b)
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
                          + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_size b).

Lemma entry_presA_trans : forall SPF LB m1 m2 m3,
  entry_presA SPF LB m1 m2 -> entry_presA SPF LB m2 m3 -> entry_presA SPF LB m1 m3.
Proof. intros SPF LB m1 m2 m3 H1 H2 a Ha K. rewrite (H2 a Ha K). apply H1; assumption. Qed.

 
Lemma entry_presA_munch : forall SPF LB W m m',
  munch W m m' -> (forall a, 0 <= a < 2 ^ 64 -> entry_keepA SPF LB a -> outside W a) -> entry_presA SPF LB m m'.
Proof.
  intros SPF LB W m m' MU HO a Ha K. apply MU. change (Z_to_bv 64 a) with (wa a). rewrite wa_unsigned by lia.
  apply HO; assumption.
Qed.

 
Local Ltac kfacts :=
  pose proof (@ATOP_lo rc);
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI, shadow_of, SHB in *;
  rewrite ?Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *.

 
Lemma entry_keep_out_frame : forall SPF LB a,
  lb_ablk LB -> ATOP + 4096 <= SPF - 224 -> SPF <= 2 ^ 47 ->
  0 <= a < 2 ^ 64 -> entry_keepA SPF LB a -> outside [(SPF + -224, SPF)] a.
Proof.
  intros SPF LB a LK H1 H2 Ha K. cbn [outside]. split; [| exact I].
  destruct K as [K|[K|[(b & Hb & K)|(a' & [K|[(c & A & n & Hb & K)|K]] & ->)]]].
  - kfacts. lia.
  - lia.
  - specialize (LK b Hb). kfacts. lia.
  - kfacts. Z.div_mod_to_equations. lia.
  - specialize (LK _ Hb). cbn in LK. kfacts. Z.div_mod_to_equations. lia.
  - kfacts. Z.div_mod_to_equations. lia.
Qed.



Lemma entry_presA_call : forall SPF LB L m m' sp,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameA.fake_out L ++ stk_out sp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameA.SM_STK) m m' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameA.fk_keep LB m m' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_fake L)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ) ->
  ATOP + 4096 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameA.SM_STK <= sp -> sp + 8 <= SPF -> SPF <= 2 ^ 47 ->
  entry_presA SPF LB m m'.
Proof.
  intros SPF LB L m m' sp AG FK FR H1 H2 H3 a Ha K.
  destruct K as [K|[K|[K|(a' & [K|[K|K]] & ->)]]].
  - apply AG. change (Z_to_bv 64 a) with (wa a). rewrite wa_unsigned by lia.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
    unfold nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameA.SM_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *.
    kfacts. intros [X|[X|[X|[X|[]]]]]; Z.div_mod_to_equations; lia.
  - apply AG. change (Z_to_bv 64 a) with (wa a). rewrite wa_unsigned by lia.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
    unfold nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameA.SM_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *.
    kfacts. intros [X|[X|[X|[X|[]]]]]; Z.div_mod_to_equations; lia.
  - apply FK; [exact Ha| left; exact K].
  - apply AG. change (Z_to_bv 64 (shadow_of a')) with (wa (shadow_of a')). rewrite wa_unsigned by exact Ha.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
    unfold nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameA.SM_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *.
    kfacts. intros [X|[X|[X|[X|[]]]]]; Z.div_mod_to_equations; lia.
  - apply FK; [exact Ha| right; exists a'; split; [exact K| reflexivity]].
  - apply AG. change (Z_to_bv 64 (shadow_of a')) with (wa (shadow_of a')). rewrite wa_unsigned by exact Ha.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
    unfold nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameA.SM_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *.
    kfacts. intros [X|[X|[X|[X|[]]]]]; Z.div_mod_to_equations; lia.
Qed.

 
Lemma entry_keep_out_fake : forall SPF LB F' a,
  lb_ablk LB ->
  (forall b, In b LB -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
                        + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_size b <= F'
                     \/ F' + 512 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr b) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk F' (F' + 512) -> F' mod 8 = 0 ->
  ATOP + 4096 <= SPF - 224 -> SPF <= 2 ^ 47 ->
  0 <= a < 2 ^ 64 -> entry_keepA SPF LB a ->
  outside [(SPF + -224, SPF); (F', F' + 512); (Z.shiftr F' 3 + SHB, Z.shiftr F' 3 + SHB + 64)] a.
Proof.
  intros SPF LB F' a LK DJ FA F8 H1 H2 Ha K. cbn [outside]. repeat split; try exact I.
  all: destruct K as [K|[K|[(b & Hb & K)|(a' & [K|[(c & A & n & Hb & K)|K]] & ->)]]];
    [ kfacts; Z.div_mod_to_equations; lia
    | kfacts; Z.div_mod_to_equations; lia
    | pose proof (DJ b Hb) as D; specialize (LK b Hb); kfacts; Z.div_mod_to_equations; lia
    | kfacts; Z.div_mod_to_equations; lia
    | pose proof (DJ _ Hb) as D; specialize (LK _ Hb); cbn in D, LK; kfacts; Z.div_mod_to_equations; lia
    | kfacts; Z.div_mod_to_equations; lia ].
Qed.



Lemma entry_keep_out_fb : forall SPF LB a,
  lb_ablk LB -> ATOP + 4096 <= SPF - 4320 -> SPF <= 2 ^ 47 -> SPF mod 32 = 0 ->
  0 <= a < 2 ^ 64 -> entry_keepA SPF LB a ->
  outside [(SPF + -4320, SPF); (Z.shiftr (SPF + -704) 3 + SHB, Z.shiftr (SPF + -704) 3 + SHB + 60)] a.
Proof.
  intros SPF LB a LK H1 H2 H3 Ha K. cbn [outside]. repeat split; try exact I.
  all: destruct K as [K|[K|[(b & Hb & K)|(a' & [K|[(c & A & n & Hb & K)|K]] & ->)]]];
    [ kfacts; Z.div_mod_to_equations; lia
    | kfacts; Z.div_mod_to_equations; lia
    | specialize (LK b Hb); kfacts; Z.div_mod_to_equations; lia
    | kfacts; Z.div_mod_to_equations; lia
    | specialize (LK _ Hb); cbn in LK; kfacts; Z.div_mod_to_equations; lia
    | kfacts; Z.div_mod_to_equations; lia ].
Qed.

Section WithSegs.
Variable segs : list Segment.

 
Lemma rw_cells_app : forall m A cs1 cs2,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells segs m A (cs1 ++ cs2) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells segs m A cs1
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2 ((WF & B0 & B1 & BA) & (W0 & W1 & WR)).
  apply cells_wf_app in WF. destruct WF as (WF1 & WF2).
  rewrite cells_bytes_app in B1, BA. rewrite cells_size_app in W1, WR. rewrite length_app in B1.
  pose proof (cells_bytes_length cs1 WF1) as L1. pose proof (cells_bytes_length cs2 WF2) as L2.
  split.
  - split; [split; [exact WF1|]|].
    + split; [exact B0|]. split; [lia|]. intros i Hi.
      rewrite (BA i ltac:(rewrite length_app; lia)). apply nth_error_app1. exact Hi.
    + split; [exact W0|]. split; [lia|]. intros i Hi. apply WR. lia.
  - split; [split; [exact WF2|]|].
    + split; [lia|]. split; [lia|]. intros i Hi.
      specialize (BA (length (cells_bytes cs1) + i)%nat ltac:(rewrite length_app; lia)).
      rewrite nth_error_app2 in BA by lia. replace (length (cells_bytes cs1) + i - length (cells_bytes cs1))%nat with i in BA by lia.
      rewrite <- BA. f_equal. f_equal. rewrite L1. lia.
    + split; [lia|]. split; [lia|]. intros i Hi.
      replace (A + Z.of_nat (cells_size cs1) + i) with (A + (Z.of_nat (cells_size cs1) + i)) by lia. apply WR. lia.
Qed.

 
Local Ltac shbyte :=
  intros i Hi; rewrite ?repeat_length in Hi; unfold nshz in Hi;
  cbn [outside OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameA.fake_out stk_out app
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges];
  unfold nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameA.SM_STK,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *;
  kfacts; repeat split; try exact I; try (intros [X|[X|[X|[X|[]]]]]); Z.div_mod_to_equations; lia.



Lemma win_low : forall SPF W L m m1 m',
  shz0 segs m (SPF - W) W -> munch [(SPF + -224, SPF)] m m1 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameA.fake_out L
     ++ stk_out (SPF + -224) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameA.SM_STK) m1 m' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_fake L)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ) ->
  ATOP <= SPF - W -> 16384 <= W -> SPF <= 2 ^ 47 -> SPF mod 32 = 0 ->
  shz0 segs m' (SPF - W) (W - 4320).
Proof.
  intros SPF W L m m1 m' Z0 MU AG FR H1 H2 H3 H4.
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub segs m (SPF - W) W (SPF - W) (W - 4320)) in Z0;
    [| lia | lia | lia | lia | lia].
  unfold shz0, u8ro in *.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_agree; [| exact AG | shbyte].
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact Z0| exact MU| shbyte].
Qed.



Lemma win_fb : forall SPF W m' mc,
  shz0 segs m' (SPF - W) (W - 4320) -> shz0 segs m' (SPF + -224 - 4096) 4096 ->
  munch [(SPF + -4320, SPF); (Z.shiftr (SPF + -704) 3 + SHB, Z.shiftr (SPF + -704) 3 + SHB + 60)] m' mc ->
  ATOP <= SPF - W -> 16384 <= W -> W mod 32 = 0 -> SPF <= 2 ^ 47 -> SPF mod 32 = 0 ->
  stk_shz0 segs mc (SPF + -704) (W - (SPF - (SPF + -704))).
Proof.
  intros SPF W m' mc A B MUA H1 H2 H3 H4 H5.
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub segs m' (SPF + -224 - 4096) 4096 (SPF + -4320) 3616) in B;
    [| lia | lia | lia | lia | lia].
  unfold stk_shz0. replace (SPF + -704 - (W - (SPF - (SPF + -704)))) with (SPF - W) by lia.
  replace (W - (SPF - (SPF + -704))) with ((W - 4320) + 3616) by lia.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_app;
    [lia | lia | lia | Z.div_mod_to_equations; lia | Z.div_mod_to_equations; lia | lia | |].
  - unfold shz0, u8ro in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact A| exact MUA| shbyte].
  - replace (SPF - W + (W - 4320)) with (SPF + -4320) by lia. unfold shz0, u8ro in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact B| exact MUA| shbyte].
Qed.

 
Lemma win_fake : forall SPF W F' m' mc,
  shz0 segs m' (SPF - W) (W - 4320) -> shz0 segs m' (SPF + -224 - 4096) 4096 ->
  munch [(SPF + -224, SPF); (F', F' + 512); (Z.shiftr F' 3 + SHB, Z.shiftr F' 3 + SHB + 64)] m' mc ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk F' (F' + 512) -> F' mod 8 = 0 ->
  ATOP <= SPF - W -> 16384 <= W -> W mod 32 = 0 -> SPF <= 2 ^ 47 -> SPF mod 32 = 0 ->
  stk_shz0 segs mc (SPF + -224) (W - (SPF - (SPF + -224))).
Proof.
  intros SPF W F' m' mc A B MUA FA F8 H1 H2 H3 H4 H5.
  unfold stk_shz0. replace (SPF + -224 - (W - (SPF - (SPF + -224)))) with (SPF - W) by lia.
  replace (W - (SPF - (SPF + -224))) with ((W - 4320) + 4096) by lia.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_app;
    [lia | lia | lia | Z.div_mod_to_equations; lia | Z.div_mod_to_equations; lia | lia | |].
  - unfold shz0, u8ro in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact A| exact MUA| shbyte].
  - replace (SPF - W + (W - 4320)) with (SPF + -224 - 4096) by lia. unfold shz0, u8ro in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact B| exact MUA| shbyte].
Qed.

 
Lemma win_w : forall SPF W m mc sp',
  stk_shw segs m SPF W -> wmono segs m mc -> SPF - W <= sp' <= SPF -> 0 <= SPF - W -> SPF <= 2 ^ 47 -> W - (SPF - sp') > 0 ->
  stk_shw segs mc sp' (W - (SPF - sp')).
Proof.
  intros SPF W m mc sp' S0 WM H1 H2 H3 H4. unfold stk_shw in *.
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ShadowKitA.shw_sub segs mc (SPF - W) W); [lia | lia | lia | lia | lia |].
  unfold shw in *. eapply wr_at_transport; [exact S0| exact WM].
Qed.

End WithSegs.
End EntryKit.
