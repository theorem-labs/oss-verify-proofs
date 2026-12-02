(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface GzHeader DeflateState InflateState Deflate DeflateApi2
  DeflateGz DeflInitLib DeflateHdrpDef.
Import -(notations) ZIface GzHeader DeflateState InflateState Deflate DeflateApi2 DeflateGz DeflInitLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsGen. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import BudApi.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogDefInit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZDefStatus.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiPostU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdNoGuardU.     From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdCpTopU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdCpParamsU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateInv Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogCompress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Export BudKeepB.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

 
Definition hdrfacts (gzh : gz_header) (ds : deflate_state) : Prop :=
  (ds_gzhead ds <> 0 ->
     (forall l, gzh_name gzh = Some l -> In 0 l) /\ (forall l, gzh_comment gzh = Some l -> In 0 l)
     /\ (forall l, gzh_extra gzh = Some l -> Z.land (gzh_extra_len gzh) 65535 <= zlength l))
  /\ (ds_gzhead ds <> 0 -> Forall (fun b => 0 <= b < 256) (match gzh_extra gzh with Some l => l | None => [] end)).

 
Definition Pdef (t : zt) (z : zstrm) (ds : deflate_state) : Prop :=
  ZdRdiStmtU.rdi_r4 ds /\ ZdRdiDefU.dsk_rdi ds z
  /\ 0 <= zs_total_in z < 2^64 /\ 0 <= zs_total_out z < 2^64 /\ -2^31 <= zs_data_type z < 2^31
  /\ DeflateHdrpDef.HDRP (hd_lookup (zt_heads t) (ds_gzhead ds)) ds
  /\ hdrfacts (hd_lookup (zt_heads t) (ds_gzhead ds)) ds.



 
Lemma cfg_nice_rangeB : forall lv, 0 <= lv <= 9 -> 0 <= cfg_nice lv <= 258.
Proof.
  intros lv H. assert (C : lv = 0 \/ lv = 1 \/ lv = 2 \/ lv = 3 \/ lv = 4 \/ lv = 5 \/ lv = 6 \/ lv = 7 \/ lv = 8 \/ lv = 9)
    by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]; vm_compute; split; discriminate.
Qed.
Lemma sLM_factsB : forall g0 gw gp gh gb b0 bw bp bh bb cs wr wb9 ml lv st0 s,
  s = sLM g0 gw gp gh gb b0 bw bp bh bb cs wr wb9 ml lv st0 Z_DEFLATED ->
  0 <= wr <= 2 -> 1 <= ml <= 9 -> 0 <= lv <= 9 -> -2^31 <= st0 < 2^31 ->
  ZdRepU.dsk_ranges4 s /\ ZdRepU.dsk_legal s /\ ZdRepU.dsk_sym s /\ ds_gzhead s = 0.
Proof.
  intros g0 gw gp gh gb b0 bw bp bh bb cs wr wb9 ml lv st0 s -> Hw Hm Hl Hs.
  pose proof (scalars_LM g0 gw gp gh gb b0 bw bp bh bb cs wr wb9 ml lv st0 Z_DEFLATED)
    as (_ & _ & _ & BSZ & _ & _ & _ & _ & _ & _ & MA & MT & SN & BV & _ & _ & _ & LF & _ & _ & _ & _ & NM & _).
  pose proof (sizes_LM g0 gw gp gh gb b0 bw bp bh bb cs wr wb9 ml lv st0 Z_DEFLATED)
    as (_ & _ & LB & _ & _ & _ & SG & _ & _ & ST & GZ & _ & _ & _ & _ & PBS & _).
  pose proof (cfg_nice_rangeB lv Hl) as CN.
  assert (L0 : 0 < Z.shiftl 1 (ml + 6)) by (rewrite Z.shiftl_1_l; apply Z.pow_pos_nonneg; lia).
  split; [unfold ZdRepU.dsk_ranges4; rewrite SG, LF, NM, MA; lia|].
  split; [unfold ZdRepU.dsk_legal; split; [unfold deflateStateCheck; rewrite ST; unfold rk_status'; destruct (wr =? 2); reflexivity|];
          rewrite MT, LF, ST, BV; try rewrite BSZ;
          unfold rk_status'; destruct (wr =? 2); unfold GZIP_STATE, INIT_STATE; lia|].
  split; [unfold ZdRepU.dsk_sym; rewrite SN, LB, PBS; lia|].
  exact GZ.
Qed.

 
Lemma sLM_Pdef : forall g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat tb,
  9 <= wb9 <= 15 -> 1 <= meml <= 9 -> 0 <= lv <= 9 -> 0 <= strat <= 4 -> 0 <= wrp <= 2 ->
  cs_next_in cs = 0 -> cs_out_rev cs = [] ->
  Pdef tb (zr_strm (zret_of_cs (ds_strm (sLM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat Z_DEFLATED)) Z_OK))
          (sLM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat Z_DEFLATED).
Proof.
  intros g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat tb Hwb Hml Hlv Hst Hwr N1 N2.
  set (S := sLM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat Z_DEFLATED).
  destruct (sLM_factsB g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat S eq_refl Hwr Hml Hlv
              ltac:(lia)) as (R4 & LEG & SYM & GZ).
  destruct (zret_LM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat Z_DEFLATED Z_OK N1 N2)
    as (_ & _ & _ & TI & TO & AD & DT).
  destruct (sizes_LM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat Z_DEFLATED)
    as (_ & _ & _ & _ & _ & _ & _ & _ & WR & ST & _).
  fold S in TI, TO, AD, DT, WR, ST.
  split; [unfold ZdRdiStmtU.rdi_r4; unfold ZdRepU.dsk_ranges4, ZdRepU.dsk_legal, ZdRepU.dsk_sym in *; tauto|].
  split; [exact (ZdRdiPostU.rdi_init g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat Z_DEFLATED _
                   Hwb Hml Hlv Hst eq_refl Hwr AD)|].
  rewrite TI, TO, DT. unfold Z_UNKNOWN. split; [lia|]. split; [lia|]. split; [lia|].
  split.
  - unfold rk_status' in ST. destruct (Z.eqb_spec wrp 2) as [E2|E2].
    + apply DeflateHdrpDef.HDRP_gzip; [exact ST| rewrite WR; exact E2].
    + apply DeflateHdrpDef.HDRP_init. exact ST.
  - unfold hdrfacts. rewrite GZ. split; intros X; exfalso; apply X; reflexivity.
Qed.

 
Lemma init2_Pdef : forall t sc cf lvl method wb ml st a g' ds tb,
  deflateInit2_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) (mkZCall [] 0 zstrm0) lvl method wb ml st
    (ZHooksD.mkG t sc cf []) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, g') ->
  fst a = Some ds -> Pdef tb (zr_strm (snd a)) ds.
Proof.
  intros t sc cf lvl method wb ml st a g' ds tb E Hs.
  destruct (ZLogDefInit.deflateInit2_run ZHooksD.req_fa t sc cf (mkZCall [] 0 zstrm0) lvl method wb ml st
              ZLogDefInit.req_fa_ok) as (r & g2 & E2 & _ & _ & CASES).
  change (ZLogDefInit.ggh t sc cf 0 []) with (ZHooksD.mkG t sc cf []) in E2. rewrite E2 in E. injection E as <- _.
  destruct CASES as [[N _]|(Hbad & _ & _ & _ & _ & _ & Hr & Hz & _)]; [rewrite N in Hs; discriminate Hs|].
  rewrite Hr in Hs. injection Hs as <-. rewrite Hz.
  destruct (ZLogDefInit.di_ranges lvl method wb ml st Hbad) as (HM & HMe & HW & HL & HS & HWr).
  unfold ZLogDefInit.gsOK. subst method. apply sLM_Pdef; try assumption; reflexivity.
Qed.


Lemma init2_14_Pdef : forall t sc cf lvl method wb ml st a g' ds tb,
  Api14.deflateInit2_14_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) (mkZCall [] 0 zstrm0) lvl method wb ml st
    (ZHooksD.mkG t sc cf []) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, g') ->
  fst a = Some ds -> Pdef tb (zr_strm (snd a)) ds.
Proof. intros t sc cf lvl method wb ml st a g' ds tb. rewrite ZLogCompress.deflateInit2_14_G0. apply init2_Pdef. Qed.



Lemma DI_strstart : forall s, DeflateInv.DI s -> 0 <= ds_strstart s <= 65536.
Proof.
  intros s [C D]. pose proof (DeflateInv.dcfg_sizes s C) as (W & _).
  pose proof (@DeflateInv.di_str _ _ _ _ D) as A. pose proof (@DeflateInv.di_look _ _ _ _ D) as L.
  pose proof (@DeflateInv.di_sl _ _ _ _ D) as E. clear C D.
  change (ds_strstart (DeflateInv.zin s)) with (ds_strstart s) in A, E.
  change (ds_lookahead (DeflateInv.zin s)) with (ds_lookahead s) in L, E.
  change (ds_w_size (DeflateInv.zin s)) with (ds_w_size s) in E. lia.
Qed.
Lemma Pdef_strstart : forall t z ds, Pdef t z ds -> 0 <= ds_strstart ds < 2 ^ 32.
Proof.
  intros t z ds (_ & R & _). destruct R as (_ & D0 & DG & _).
  assert (X : 0 <= ds_strstart ds <= 65536); [| change (2 ^ 32) with 4294967296; lia].
  destruct (Z.eq_dec (ds_gzhead ds) 0) as [G|G]; [exact (DI_strstart ds (D0 G))|].
  destruct (DG G) as (RD & _). destruct RD as (D & _). pose proof (DI_strstart _ D) as X.
  replace (ds_strstart (ZdRdiDefU.r_hn ds)) with (ds_strstart ds) in X; [exact X|].
  unfold ZdRdiDefU.r_hn, ZdRdiDefU.r_zb, ZdRdiDefU.r_hs, ZdRdiDefU.r_sg. destruct (ZdRdiDefU.r_hz ds); reflexivity.
Qed.

 
Ltac kb_tail :=
  repeat lazymatch goal with
         | |- dT (dbud ?X) (bindD _ _) _ => eapply (dT_bind _ _ _ (fun _ => dbud X)); [solve [apply KR_dbud; kr_tac]| intros ?]
         | |- dT _ (if _ then _ else _) _ => apply dT_if
         | |- dT _ (match ?x with _ => _ end) _ => destruct x eqn:?
         | |- dT _ (DslPrimD.ret _) _ => apply dT_ret; auto
         | |- dT _ (retD _) _ => apply dT_ret; auto
         | |- dT _ (let _ := _ in _) _ => cbv zeta
         end.

Section Push.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation MD := (DslMonad.MD St ptr zt zobj).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation KILLD := (z_killS (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree) (zkillD_gz dmalloc dfree)).    
  #[local] Abbreviation ZS := (z_stepD_all dmalloc dfree get_so set_so).

   
  Definition PSd (d : DS) : Prop := forall i z ds, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) -> Pdef (d_t d) z ds.
  Definition SB (d : DS) : Prop := Forall hbytes_ok (d_h d) /\ bytes_ok (d_prog d).

   
   
   
  Definition KT {A} (m : MD A) : Prop :=
    forall h t p, dT (fun d => d_h d = h /\ d_t d = t /\ d_prog d = p) m (fun _ d => d_h d = h /\ d_t d = t /\ d_prog d = p).

  Lemma KT_ret : forall {A} (a : A), KT (retD a).
  Proof. intros A a h t p. apply dT_ret. auto. Qed.
  Lemma KT_bind : forall {A B} (m : MD A) (f : A -> MD B), KT m -> (forall a, KT (f a)) -> KT (bindD m f).
  Proof. intros A B m f Hm Hf h t p. eapply dT_bind; [exact (Hm h t p)| intros a; exact (Hf a h t p)]. Qed.
  Lemma KT_get : KT getD.
  Proof. intros h t p. apply dT_get. auto. Qed.
  Lemma KT_modify : forall f, (forall d : DS, d_h (f d) = d_h d /\ d_t (f d) = d_t d /\ d_prog (f d) = d_prog d) -> KT (modifyD f).
  Proof. intros f Hf h t p. apply dT_modify. intros d (E1 & E2 & E3). destruct (Hf d) as (F1 & F2 & F3). rewrite F1, F2, F3. auto. Qed.
  Lemma KT_pure : forall {A} (f : DS -> A * DS),
    (forall d, d_h (snd (f d)) = d_h d /\ d_t (snd (f d)) = d_t d /\ d_prog (snd (f d)) = d_prog d) -> KT (pureD f).
  Proof. intros A f Hf h t p. apply dT_pure. intros d (E1 & E2 & E3). destruct (Hf d) as (F1 & F2 & F3). rewrite F1, F2, F3. auto. Qed.
  Lemma KT_liftP : forall {A} (ma : Monad.M St A), KT (liftP ma).
  Proof. intros A ma h t p. apply dT_liftP. auto. Qed.
  Lemma KT_unr : forall {A}, KT (unrD (A:=A)).
  Proof. intros A h t p. apply dT_unr. Qed.
  Lemma KT_if : forall {A} (b : bool) (m1 m2 : MD A), KT m1 -> KT m2 -> KT (if b then m1 else m2).
  Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.

  Ltac kt_side := intros; cbn beta iota zeta;
    repeat match goal with
           | |- context [if ?b then _ else _] => destruct b
           | |- context [match ?x with _ => _ end] => destruct x
           end; repeat split; reflexivity.
  Ltac kt_step :=
    first [ apply KT_ret | apply KT_bind; [| intros] | apply KT_get | apply KT_liftP | apply KT_unr | apply KT_if
          | apply KT_modify; kt_side | apply KT_pure; kt_side
          | lazymatch goal with |- KT (match ?x with _ => _ end) => destruct x end ].

  Lemma KT_u8 : KT (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u8 (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj)).
  Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u8. kt_step. Qed.
  Lemma KT_u16 : KT (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u16 (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj)).
  Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u16, DslPrimD.ret. repeat first [apply KT_u8 | kt_step]. Qed.
  Lemma KT_choice : forall n, KT (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_choice (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj) n).
  Proof. intros n. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_choice, DslPrimD.ret. repeat first [apply KT_u8 | kt_step]. Qed.
  Lemma KT_flag : KT (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_flag (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj)).
  Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_flag, DslPrimD.ret, DslPrimD.modify. repeat first [apply KT_u8 | kt_step]. Qed.
  Lemma KT_bounded : forall cap, KT (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_bounded (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj) Lz cap).
  Proof. intros cap. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_bounded, DslPrimD.ret. repeat first [apply KT_u16 | kt_step]. Qed.
  Lemma KT_zalloc : forall n, KT (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc (T:=zt) (H:=zobj) dmalloc Lz n).
  Proof. intros n. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc, DslPrimD.ret, DslPrimD.modify. repeat kt_step. Qed.
  Lemma KT_note : forall line, KT (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_note (ptr:=ptr) (T:=zt) (H:=zobj) get_so set_so Lz line).
  Proof. intros line. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_note, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_vnote_v, emitD, DslPrimD.ret, DslPrimD.modify. repeat kt_step. Qed.
  Lemma KT_tget : KT (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj)).
  Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget. kt_step. Qed.
  Lemma KT_replay : forall log, KT (replayD (T:=zt) (H:=zobj) dmalloc dfree log).
  Proof.
    induction log as [|[b req|tk|b] log IH]; cbn [replayD]; unfold DslPrimD.ret, DslPrimD.modify.
    - kt_step.
    - repeat first [exact IH | kt_step].
    - exact IH.
    - repeat first [exact IH | kt_step].
  Qed.
  Lemma KT_zlift : forall {A} req garb (m : zhooks zghost -> SM zghost A),
    KT (ZHooksD.zliftD (T:=zt) (H:=zobj) dmalloc dfree req garb m).
  Proof.
    intros A req garb m. unfold ZHooksD.zliftD, DslPrimD.ret, DslPrimD.modify.
    apply KT_bind; [apply KT_get| intros d]. destruct (m _ _) as [[a g]|bs k|code|k]; repeat first [apply KT_replay | kt_step].
  Qed.

   
   
   
  Definition tri (J : DS -> Prop) : Prop :=
    forall d d', J d -> d_h d' = d_h d -> d_t d' = d_t d -> d_prog d' = d_prog d -> J d'.

  Lemma dT_KT : forall {A} (m : MD A) (J : DS -> Prop), tri J -> KT m -> dT J m (fun _ => J).
  Proof.
    intros A m J TJ H. apply dT_at. intros d0 J0.
    eapply dT_conseq; [exact (H (d_h d0) (d_t d0) (d_prog d0))| intros d Ed; subst d; auto|].
    intros a d (E1 & E2 & E3). exact (TJ d0 d J0 E1 E2 E3).
  Qed.

   
  

   
  Definition KTH {A} (m : MD A) : Prop :=
    forall h th p, dT (fun d => d_h d = h /\ zt_heads (d_t d) = th /\ d_prog d = p) m
                      (fun _ d => d_h d = h /\ zt_heads (d_t d) = th /\ d_prog d = p).
  Definition triH (J : DS -> Prop) : Prop :=
    forall d d', J d -> d_h d' = d_h d -> zt_heads (d_t d') = zt_heads (d_t d) -> d_prog d' = d_prog d -> J d'.
  Lemma KTH_of_KT : forall {A} (m : MD A), KT m -> KTH m.
  Proof.
    intros A m H h th p. apply dT_at. intros d0 (E1 & E2 & E3).
    eapply dT_conseq; [exact (H (d_h d0) (d_t d0) (d_prog d0))| intros d Ed; subst d; auto|].
    intros a d (F1 & F2 & F3). rewrite F1, F2, F3. split; [exact E1| split; [exact E2| exact E3]].
  Qed.
  Lemma KTH_bind : forall {A B} (m : MD A) (f : A -> MD B), KTH m -> (forall a, KTH (f a)) -> KTH (bindD m f).
  Proof. intros A B m f Hm Hf h th p. eapply dT_bind; [exact (Hm h th p)| intros a; exact (Hf a h th p)]. Qed.
  Lemma KTH_modify : forall f,
    (forall d : DS, d_h (f d) = d_h d /\ zt_heads (d_t (f d)) = zt_heads (d_t d) /\ d_prog (f d) = d_prog d) -> KTH (modifyD f).
  Proof.
    intros f Hf h th p. apply dT_modify. intros d (E1 & E2 & E3). destruct (Hf d) as (F1 & F2 & F3). rewrite F1, F2, F3.
    split; [exact E1| split; [exact E2| exact E3]].
  Qed.
  Lemma dT_KTH : forall {A} (m : MD A) (J : DS -> Prop), triH J -> KTH m -> dT J m (fun _ => J).
  Proof.
    intros A m J TJ H. apply dT_at. intros d0 J0.
    eapply dT_conseq; [exact (H (d_h d0) (zt_heads (d_t d0)) (d_prog d0))| intros d Ed; subst d; auto|].
    intros a d (E1 & E2 & E3). exact (TJ d0 d J0 E1 E2 E3).
  Qed.
   
  Lemma KTH_kill_gz : forall g, KTH (zkillD_gz dmalloc dfree g).
  Proof.
    intros g. unfold zkillD_gz, ZHooksS.zliftS, DslPrimD.ret, DslPrimD.modify.
    repeat first [ apply KTH_bind; [| intros]
                 | apply KTH_modify; intros; repeat split; reflexivity
                 | lazymatch goal with |- KTH (match ?x with _ => _ end) => destruct x end
                 | apply KTH_of_KT; solve [first [apply KT_replay | apply KT_get | apply KT_ret | apply KT_unr]] ].
  Qed.

  Lemma tall_and : forall {R} (P Q : R -> Prop) (t : itree node (exc R)), tall P t -> tall Q t -> tall (fun r => P r /\ Q r) t.
  Proof. induction t as [[|r]|n k IH]; cbn; intros HP HQ; auto. Qed.
  Lemma dT_and : forall {A} (m : MD A) (P : DS -> Prop) (Q1 Q2 : A -> DS -> Prop),
    dT P m Q1 -> dT P m Q2 -> dT P m (fun a d => Q1 a d /\ Q2 a d).
  Proof. intros A m P Q1 Q2 H1 H2 d s HP. apply tall_and; [exact (H1 d s HP)| exact (H2 d s HP)]. Qed.

  Lemma dT_bounded_val : forall (P : DS -> Prop) cap, dT P (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_bounded (St:=St) (ptr:=ptr) Lz cap) (fun n _ => (n <= cap)%N).
  Proof.
    intros P cap. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_bounded, DslPrimD.ret. eapply (dT_bind _ _ _ (fun _ _ => True)); [intros d s _; apply tall_true|].
    intros x. apply dT_ret. intros d _.
    match goal with |- (Z.to_N x mod (?c + 1) <= cap)%N =>
      pose proof (N.mod_upper_bound (Z.to_N x) (c + 1) ltac:(lia)); destruct (N.ltb_spec (DSL_BUF_MAX Lz) cap); lia end.
  Qed.

  Lemma dT_fill_val : forall (P : DS -> Prop) n,
    dT P (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_fill (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj) n) (fun bs _ => bytes_ok bs /\ length bs = N.to_nat n).
  Proof.
    intros P n. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_fill. apply dT_pure. intros d _.
    pose proof (fill_bytes_ok (N.to_nat n) (d_rng d) (@nil DslBytes.byte) (Forall_nil _)) as HB.
    pose proof (fill_bytes_len (N.to_nat n) (d_rng d) (@nil DslBytes.byte)) as HL.
    destruct (fill_bytes (N.to_nat n) (d_rng d) []) as [bs x]. cbn [fst snd length] in *. split; [exact HB| rewrite Nat.add_0_r in HL; exact HL].
  Qed.

  Lemma dT_take_val : forall cap, dT (fun d : DS => bytes_ok (d_prog d)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_take (St:=St) (ptr:=ptr) Lz cap)
    (fun bs _ => bytes_ok bs /\ (length bs <= N.to_nat cap)%nat).
  Proof.
    intros cap. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_take.
    eapply (dT_bind _ _ _ (fun want d => bytes_ok (d_prog d) /\ (want <= cap)%N)).
    { apply dT_and; [eapply dT_conseq; [apply (dT_KT _ (fun d : DS => bytes_ok (d_prog d))); [| apply KT_bounded]| auto| auto]|].
      - intros d d' H _ _ E. rewrite E. exact H.
      - apply dT_bounded_val. }
    intros want. apply dT_pure. intros d [HP Hw]. cbn [fst snd].
    set (w := if d_fe d - d_pc d <? Z.of_N want then d_fe d - d_pc d else Z.of_N want).
    set (w' := if w <? 0 then 0 else w).
    assert (Hw' : 0 <= w' <= Z.of_N want)
      by (subst w' w; destruct (Z.ltb_spec (d_fe d - d_pc d) (Z.of_N want)); [destruct (Z.ltb_spec (d_fe d - d_pc d) 0)| destruct (Z.ltb_spec (Z.of_N want) 0)]; lia).
    clearbody w'. split; [unfold zslice; apply bytes_ok_firstn, bytes_ok_skipn; exact HP|].
    unfold zslice. rewrite length_firstn. lia.
  Qed.

  Lemma dT_hget_e : forall (J : DS -> Prop) kind, tri J ->
    dT J (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget (St:=St) (ptr:=ptr) Lz kind)
       (fun g d => J d /\ match g with Some (slot, e) => nthN slot (d_h d) h_empty = e | None => True end).
  Proof.
    intros J kind TJ. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget. eapply dT_bind; [apply (dT_KT _ J TJ (KT_choice _))| intros start].
    apply dT_pure. intros d Jd. destruct (hscan _ _ _ _ _ _); cbn; auto.
  Qed.

   
  Lemma dT_stage_val : forall cap kind (J : DS -> Prop), tri J ->
    dT (fun d => J d /\ SB d) (stageD (St:=St) (ptr:=ptr) cap kind)
       (fun bs d => (J d /\ SB d) /\ bytes_ok bs /\ (length bs <= N.to_nat cap)%nat).
  Proof.
    intros cap kind J TJ.
    assert (TJS : tri (fun d => J d /\ SB d)).
    { intros d d' [Jd [S1 S2]] E1 E2 E3. split; [exact (TJ d d' Jd E1 E2 E3)|]. unfold SB. rewrite E1, E3. split; assumption. }
    unfold stageD, DslPrimD.ret.
    eapply dT_bind; [apply (dT_KT _ _ TJS (KT_choice _))| intros pick].
    eapply (dT_bind _ _ _ (fun r d => (J d /\ SB d)
                                        /\ (forall bs, r = Some bs -> bytes_ok bs /\ (length bs <= N.to_nat cap)%nat))).
    { destruct (_ && _)%bool; [| apply dT_ret; intros d H; split; [exact H| intros bs E; discriminate E]].
      eapply dT_bind; [apply (dT_hget_e _ kind TJS)| intros g].
      destruct g as [[slot e]|]; [| apply dT_ret; intros d [H _]; split; [exact H| intros bs E; discriminate E]].
      destruct (h_p e) as [o|] eqn:He; [| apply dT_ret; intros d [H _]; split; [exact H| intros bs E; discriminate E]].
      apply dT_ret. intros d [[Jd [SH SP]] Es]. split; [split; [exact Jd| split; assumption]|]. intros bs E. injection E as <-.
      assert (HO : bytes_ok (zobj_bytes o)).
      { destruct (Nat.lt_ge_cases (N.to_nat slot) (length (d_h d))) as [Hl|Hl].
        - rewrite nthN_nth in Es. pose proof (proj1 (Forall_forall _ _) SH e ltac:(rewrite <- Es; apply nth_In; exact Hl)) as HB.
          destruct o as [bs|bs|z' ds'|z' st'|g'|fd']; cbn; try constructor; apply HB; [left| right]; exact He.    
        - rewrite nthN_nth, nth_overflow in Es by exact Hl. subst e. discriminate He. }
      split; [unfold zfirstn; apply bytes_ok_firstn; exact HO|].
      unfold zfirstn. rewrite length_firstn. destruct (Z.ltb_spec (Z.of_N cap) (h_n e)); lia. }
    intros r. destruct r as [bs|].
    - apply dT_ret. intros d [H Hr]. split; [exact H| exact (Hr bs eq_refl)].
    - apply dT_conseq with (P := fun d => J d /\ SB d) (Q := fun bs d => (J d /\ SB d) /\ bytes_ok bs /\ (length bs <= N.to_nat cap)%nat);
        [| intros d [H _]; exact H| auto].
      destruct (pick =? 1)%N.
      + apply dT_and; [apply (dT_KT _ _ TJS); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_take; repeat first [apply KT_bounded | kt_step]|].
        eapply dT_conseq; [apply dT_take_val| intros d [_ [_ HP]]; exact HP| auto].
      + eapply dT_bind; [apply dT_and; [apply (dT_KT _ _ TJS (KT_bounded _))| apply dT_bounded_val]| intros n]. cbv beta. apply dT_pre_and. intros Hnc.
        destruct (N.eqb_spec n 0) as [->|Hn0].
        * apply dT_ret. intros d H. split; [exact H| split; [constructor| cbn; lia]].
        * apply dT_and; [apply (dT_KT _ _ TJS); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_fill; kt_step|].
          eapply dT_conseq; [apply dT_fill_val| intros d H; exact H|]. intros bs d [HB HL]. split; [exact HB| lia].
  Qed.

  Lemma dT_tget_val : forall (P : DS -> Prop), dT P (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj)) (fun t d => P d /\ t = d_t d).
  Proof. intros P. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget. apply dT_pure. intros d Pd. cbn. auto. Qed.

  Lemma dT_hdget_val : forall (P : DS -> Prop) id, tri P ->
    dT P (hd_get (St:=St) (ptr:=ptr) id) (fun g d => P d /\ g = hd_lookup (zt_heads (d_t d)) id).
  Proof.
    intros P id TP. unfold hd_get, DslPrimD.ret. eapply dT_bind; [apply dT_tget_val| intros t].
    apply dT_ret. intros d [Pd ->]. auto.
  Qed.

   
  Lemma Forall_set_nth' : forall {A} (P : A -> Prop) (l : list A) i v, Forall P l -> P v -> Forall P (set_nth i l v).
  Proof. intros A P l. induction l as [|x l IH]; intros [|i] v H Hv; cbn; inversion H; subst; constructor; auto. Qed.
  Lemma SB_set : forall (d : DS) i e, SB d -> hbytes_ok e -> SB (sd_h d (set_nthN i (d_h d) e)).
  Proof.
    intros d i e [SH SP] He. destruct d. cbn in *. split; [| exact SP].
    rewrite set_nthN_set_nth. apply Forall_set_nth'; assumption.
  Qed.
  Lemma hbytes_def : forall kind z ds n, hbytes_ok {| h_kind := kind; h_p := Some (ZO_def z ds); h_n := n |}.
  Proof. intros kind z ds n bs [E|E]; discriminate E. Qed.

   
  

  Lemma dT_hput_def_full : forall B kind z ds n (t0 : zt), sp3 ds <= B ->
    dT (fun d => dbud B d /\ SB d /\ zt_heads (d_t d) = zt_heads t0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput (St:=St) Lz KILLD kind (Some (ZO_def z ds)) n)
       (fun _ d => dbud B d /\ SB d /\ zt_heads (d_t d) = zt_heads t0).
  Proof.
    intros B kind z ds n t0 Hb.
    assert (TJ : triH (fun d : DS => dbud B d /\ SB d /\ zt_heads (d_t d) = zt_heads t0)).
    { intros d d' (Bd & [S1 S2] & Td) E1 E2 E3. split; [eapply dbud_eqh; [exact Bd| exact E1]|].
      split; [unfold SB; rewrite E1, E3; split; assumption| rewrite E2; exact Td]. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hclear, DslPrimD.ret, DslPrimD.modify.
    eapply dT_bind; [apply (dT_KTH _ _ TJ (KTH_of_KT _ (KT_choice _)))| intros slot].
    eapply (dT_bind _ _ _ (fun _ d => dbud B d /\ SB d /\ zt_heads (d_t d) = zt_heads t0)); [| intros ?].
    { eapply dT_bind; [apply (dT_KTH _ _ TJ); apply KTH_of_KT; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.handle_at; kt_step| intros e].
      destruct (h_kind e =? 0); [apply dT_ret; auto|].
      eapply (dT_bind _ _ _ (fun _ d => dbud B d /\ SB d /\ zt_heads (d_t d) = zt_heads t0)).
      - apply dT_modify. intros d (Bd & Sd & Td). split; [apply dbud_set; [exact Bd| cbn; intros ? ? E; discriminate E]|].
        split; [apply SB_set; [exact Sd| intros bs [E|E]; discriminate E]| destruct d; exact Td].
      - intros ?. apply (dT_KTH _ _ TJ). unfold z_killS.    
        destruct (h_p e) as [[bs|bs|z' ds'|z' st'|g'|fd']|]; cbv beta iota;    
          repeat first [ apply KTH_kill_gz
                       | apply KTH_of_KT; unfold zkillD_def, zkillD_inf, DslPrimD.ret; solve [repeat first [apply KT_zlift | kt_step]]
                       | apply KTH_bind; [| intros] ]. }
    eapply (dT_bind _ _ _ (fun _ d => dbud B d /\ SB d /\ zt_heads (d_t d) = zt_heads t0)); [| intros ?; apply dT_ret; auto].
    apply dT_modify. intros d (Bd & Sd & Td). split; [apply dbud_set; [exact Bd| cbn; intros ? ? E; injection E as <- <-; exact Hb]|].
    split; [apply SB_set; [exact Sd| apply hbytes_def]| destruct d; exact Td].
  Qed.

   
  Definition WP (w : option defh) (d : DS) : Prop :=
    match w with Some (_, _, z, ds) => Pdef (d_t d) z ds | None => True end.

  Lemma dT_want_def_ps : forall B, 0 <= B ->
    dT (fun d => dbud B d /\ PSd d /\ SB d) (want_def dmalloc dfree get_so set_so)
       (fun w d => (dbud B d /\ SB d) /\ WB B w /\ WP w d).
  Proof.
    intros B HB. unfold want_def, DslPrimD.ret, znote. cbv zeta.
    apply dT_at. intros d0 (B0 & P0 & S0).
    assert (TJ0 : tri (fun d : DS => d_h d = d_h d0 /\ d_t d = d_t d0 /\ d_prog d = d_prog d0)).
    { intros d d' (E1 & E2 & E3) F1 F2 F3. rewrite F1, F2, F3. auto. }
    eapply (dT_bind _ _ _ (fun g d => (d_h d = d_h d0 /\ d_t d = d_t d0 /\ d_prog d = d_prog d0) /\ match g with Some (slot, e) => nthN slot (d_h d) h_empty = e | None => True end));
      [eapply dT_conseq; [apply (dT_hget_e _ _ TJ0)| intros d Ed; subst d; auto| auto]| intros g].
    destruct g as [[slot e]|].
    - apply dT_at. intros d1 [(E1 & E2 & E3) Es]. destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|] eqn:He;    
        apply dT_ret; intros d Ed; subst d; cbn [WB WP];
        (split; [split; [eapply dbud_eqh; [exact B0| exact E1]| unfold SB; rewrite E1, E3; exact S0]|]);
        try (split; exact I).
      rewrite <- Es in He. rewrite E1 in He. split; [exact (B0 _ _ _ He)| rewrite E2; exact (P0 _ _ _ He)].
    - apply dT_at. intros d1 [(E1 & E2 & E3) _].
      assert (TJ : tri (fun d : DS => dbud B d /\ SB d /\ d_t d = d_t d0)).
      { intros d d' (Bd & [S1 S2] & Td) F1 F2 F3. split; [eapply dbud_eqh; [exact Bd| exact F1]|].
        split; [unfold SB; rewrite F1, F3; split; assumption| rewrite F2; exact Td]. }
      apply (dT_conseq _ (fun d => dbud B d /\ SB d /\ d_t d = d_t d0) _ (fun w d => (dbud B d /\ SB d) /\ WB B w /\ WP w d));
        [| intros d Ed; subst d; split; [eapply dbud_eqh; [exact B0| exact E1]|];
           split; [unfold SB; rewrite E1, E3; exact S0| exact E2]| auto].
      eapply dT_bind; [apply (dT_KT _ _ TJ (KT_zalloc _))| intros ok]. destruct (negb ok).
      { apply dT_ret. intros d (Bd & Sd & _). split; [split; assumption| split; exact I]. }
      repeat (eapply dT_bind; [apply (dT_KT _ _ TJ (KT_choice _))| intros ?]).
      eapply dT_bind.
      { apply dT_and; [apply (dT_KT _ _ TJ (KT_zlift _ _ _))|].
        eapply dT_conseq; [eapply (dT_zlift_val dmalloc dfree _ _ _
                 (fun a => forall ds, fst a = Some ds -> sp3 ds = 0 /\ forall tb, Pdef tb (zr_strm (snd a)) ds))| intros d (Bd & _); exact Bd| intros xa0 xd0 [_ HR0]; exact HR0].
        intros xt xsc xcf xa xg xE xds xHs. split; [exact (init2_sp3 xt xsc xcf _ _ _ _ _ _ xa xg xds xE xHs)|].
        intros xtb. exact (init2_Pdef xt xsc xcf _ _ _ _ _ xa xg xds xtb xE xHs). }
      intros r. destruct r as [os zr]. cbv beta.
      apply (dT_conseq _ (fun d => (dbud B d /\ SB d /\ d_t d = d_t d0)
                                   /\ (forall ds, os = Some ds -> sp3 ds = 0 /\ forall tb, Pdef tb (zr_strm zr) ds)) _
                         (fun w d => (dbud B d /\ SB d) /\ WB B w /\ WP w d));
        [| intros d [H1 H2]; split; [exact H1| exact H2]| auto].
      apply dT_pre_and. intros HP.
      eapply dT_bind; [apply (dT_KT _ _ TJ (KT_note _))| intros ?].
      destruct os as [ds|]; [| apply dT_ret; intros d (Bd & Sd & _); split; [split; assumption| split; exact I]].
      destruct (zr_rc zr =? Z_OK); [| apply dT_ret; intros d (Bd & Sd & _); split; [split; assumption| split; exact I]].
      destruct (HP ds eq_refl) as [H0 HPd].
      eapply dT_bind; [eapply dT_conseq; [apply (dT_hput_def_full B _ _ _ _ (d_t d0)); lia|    
                         intros d (Bd & Sd & Td); split; [exact Bd| split; [exact Sd| rewrite Td; reflexivity]]| intros ? d H; exact H]| intros slot].
      apply dT_ret. intros d (Bd & Sd & Td). split; [split; assumption|]. cbn [WB WP]. split; [lia|].
      exact (HPd (d_t d)).
  Qed.

  Lemma def_flushes_range : forall fl, Z_NO_FLUSH <= def_flushes fl <= Z_TREES.
  Proof.
    intros fl. unfold def_flushes. rewrite nthN_nth.
    destruct (N.to_nat fl) as [|[|[|[|[|[|[|k]]]]]]]; cbn; unfold Z_NO_FLUSH, Z_TREES;
      try (destruct k; cbn); unfold Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_FINISH, Z_BLOCK; lia.
  Qed.

   
  Lemma kb_op10 : forall B, BUD_F <= B ->
    dT (fun d => dbud B d /\ PSd d /\ SB d) (ZS 10) (fun _ => dbud (B + BUD_W)).
  Proof.
    intros B HB. assert (H0 : 0 <= B) by (unfold BUD_F in HB; lia).
    cbn [z_stepD_all]. unfold op_def_push_r2, znote, zreport. cbv zeta.
    eapply dT_bind; [apply (dT_want_def_ps B H0)| intros w]. cbv beta.
    destruct w as [[[[slot hn] z] ds]|]; cbn [WB WP].
    2: { apply (dT_conseq _ (dbud (B + BUD_W)) _ (fun _ => dbud (B + BUD_W)));
           [| intros d [[Bd _] _]; eapply dbud_mono; [exact Bd| unfold BUD_W; lia]| auto].
         kb_tail. }
    set (J := fun d : DS => dbud B d /\ Pdef (d_t d) z ds).
    assert (TJ : tri J).
    { intros d d' [Bd Pd] E1 E2 E3. split; [eapply dbud_eqh; [exact Bd| exact E1]| rewrite E2; exact Pd]. }
    apply (dT_conseq _ (fun d => (J d /\ SB d) /\ sp3 ds <= B) _ (fun _ => dbud (B + BUD_W)));
      [| intros d [[Bd Sd] [Wb Pd]]; split; [split; [split; assumption| exact Sd]| exact Wb]| auto].
    apply dT_pre_and. intros WBw.
     
    eapply dT_bind; [apply dT_tget_val| intros t]. cbv beta.
    set (J1 := fun d : DS => J d /\ t = d_t d).
    assert (TJ1 : tri J1).
    { intros d d' [Jd Et] E1 E2 E3. split; [exact (TJ d d' Jd E1 E2 E3)| rewrite E2; exact Et]. }
    apply (dT_conseq _ (fun d => J1 d /\ SB d) _ (fun _ => dbud (B + BUD_W)));
      [| intros d [[Jd Sd] Et]; split; [split; assumption| exact Sd]| auto].
    destruct (negb (zt_in_ok t && zt_out_ok t)).
    { apply dT_ret. intros d [[[Bd _] _] _]. eapply dbud_mono; [exact Bd| unfold BUD_W; lia]. }
     
    eapply dT_bind; [apply (dT_stage_val _ _ J1 TJ1)| intros inb]. cbv beta. apply dT_pre_and. intros [IB IL].
     
    assert (TJS : tri (fun d => J1 d /\ SB d)).
    { intros d d' [Jd [S1 S2]] E1 E2 E3. split; [exact (TJ1 d d' Jd E1 E2 E3)|]. unfold SB. rewrite E1, E3. split; assumption. }
    eapply dT_bind; [apply dT_and; [apply (dT_KT _ _ TJS (KT_bounded _))| apply dT_bounded_val]| intros oc].
    cbv beta. apply dT_pre_and. intros OC.
     
    eapply dT_bind; [apply (dT_KT _ _ TJS (KT_choice _))| intros fl].
     
    eapply dT_bind; [apply (dT_hdget_val _ _ TJS)| intros gzh]. cbv beta.
    apply dT_at. intros dc [[[[Bc Pc] Etc] Sc] Eg].
     
    assert (BAD : dslp_deflate_bad gzh ds (zlength inb) (Z.of_N oc) (def_flushes fl) = false).
    { destruct Pc as (R4 & RD & _). exact (ZdNoGuardU.rdi_deflate_bad_false gzh ds z _ _ _ RD). }
    destruct (deflate_gm gzh ds (mkZCall inb (Z.of_N oc) z) (def_flushes fl)) as [ds' zr] eqn:EG.
     
    assert (BND : sp3 ds' <= B + BUD_W).
    { assert (LIN : Z.of_nat (length inb) <= 8192) by (unfold SC_IN in IL; lia).
      assert (OCZ : 0 <= Z.of_N oc <= 16384) by (unfold SC_OUT in OC; lia).
      destruct Pc as (R4 & RD & TI & TO & DT & HD & HF1 & HF2). rewrite <- Eg in HD, HF1, HF2.
      pose proof (ZdCpTopU.cprime_deflate_ok gzh ds z inb (Z.of_N oc) (def_flushes fl) R4 RD TI TO DT IB
                    ltac:(unfold ZIface.zlength; change (2 ^ 31) with 2147483648; lia) ltac:(change (2 ^ 31) with 2147483648; lia) (def_flushes_range fl) BAD HD HF1 HF2) as C.
      rewrite EG in C. cbn [fst] in C. unfold sp3 in *. unfold BUD_W, BUD_F, ZIface.zlength in *. change (2 ^ 16) with 65536 in C. lia. }
    apply (dT_conseq _ (dbud (B + BUD_W)) _ (fun _ => dbud (B + BUD_W)));
      [| intros d Ed; subst d; eapply dbud_mono; [exact Bc| unfold BUD_W; lia]| auto].
    eapply (dT_bind _ _ _ (fun _ => dbud (B + BUD_W)));
      [apply dT_hstore_bnd; intros z' ds'' Ehs; injection Ehs as <- <-; exact BND| intros ?].
    kb_tail.
  Qed.

  

  Lemma kb_op4 : forall B, BUD_F <= B ->
    dT (fun d => dbud B d /\ PSd d /\ SB d) (ZS 4) (fun _ => dbud (B + BUD_W)).
  Proof.
    intros B HB. assert (H0 : 0 <= B) by (unfold BUD_F in HB; lia).
    cbn [z_stepD_all]. unfold op_def_params_r2, znote, zreport. cbv zeta.
    eapply dT_bind; [apply (dT_want_def_ps B H0)| intros w]. cbv beta.
    destruct w as [[[[slot hn] z] ds]|]; cbn [WB WP].
    2: { apply (dT_conseq _ (dbud (B + BUD_W)) _ (fun _ => dbud (B + BUD_W)));
           [| intros d [[Bd _] _]; eapply dbud_mono; [exact Bd| unfold BUD_W; lia]| auto].
         kb_tail. }
    set (J := fun d : DS => dbud B d /\ Pdef (d_t d) z ds).
    assert (TJ : tri J).
    { intros d d' [Bd Pd] E1 E2 E3. split; [eapply dbud_eqh; [exact Bd| exact E1]| rewrite E2; exact Pd]. }
    apply (dT_conseq _ (fun d => J d /\ sp3 ds <= B) _ (fun _ => dbud (B + BUD_W)));
      [| intros d [[Bd Sd] [Wb Pd]]; split; [split; assumption| exact Wb]| auto].
    apply dT_pre_and. intros WBw.
    eapply dT_bind; [apply (dT_KT _ _ TJ (KT_choice _))| intros lv].
    eapply dT_bind; [apply (dT_KT _ _ TJ (KT_choice _))| intros stc].
    eapply dT_bind; [apply (dT_KT _ _ TJ KT_tget)| intros t].
    destruct (negb (zt_out_ok t)).
    { apply dT_ret. intros d [Bd _]. eapply dbud_mono; [exact Bd| unfold BUD_W; lia]. }
     
    eapply (dT_bind _ _ _ (fun _ => J)).
    { unfold hstore, DslPrimD.modify. apply dT_modify. intros d [Bd Pd].
      split; [apply dbud_set; [exact Bd| cbn; intros z' ds' E; injection E as <- <-; exact WBw]| destruct d; exact Pd]. }
    intros ?.
    eapply dT_bind; [apply dT_and; [apply (dT_KT _ _ TJ (KT_bounded _))| apply dT_bounded_val]| intros oc].
    cbv beta. apply dT_pre_and. intros OC.
    eapply dT_bind; [apply (dT_hdget_val _ _ TJ)| intros gzh]. cbv beta.
    apply dT_at. intros dc [[Bc Pc] Eg].
    

    assert (FB : (dslp_params_flush ds (-1 + Z.of_N lv) (Z.of_N stc)
                  && dslp_deflate_bad gzh ds 0 (Z.of_N oc) Z_BLOCK) = false).
    { destruct Pc as (R4 & RD & _). rewrite (ZdNoGuardU.rdi_deflate_bad_false gzh ds z _ _ _ RD). apply Bool.andb_false_r. }
    destruct (deflateParams_pm gzh ds (mkZCall [] (Z.of_N oc) z) (-1 + Z.of_N lv) (Z.of_N stc)) as [ds' zr] eqn:EP.
    assert (BND : sp3 ds' <= B + BUD_W).
    { assert (OCZ : 0 <= Z.of_N oc <= 16384) by (unfold SC_OUT in OC; lia).
      destruct Pc as (R4 & RD & TI & TO & DT & HD & HF1 & HF2). rewrite <- Eg in HD, HF1, HF2.
      apply andb_false_iff in FB.
      pose proof (ZdCpParamsU.cprime_params_ok gzh ds z (Z.of_N oc) (-1 + Z.of_N lv) (Z.of_N stc) R4 RD TI TO DT
                    ltac:(change (2 ^ 31) with 2147483648; lia) FB HD HF1 HF2) as C.
      rewrite EP in C. cbn [fst] in C. unfold sp3 in *. unfold BUD_W, BUD_F in *. change (2 ^ 16) with 65536 in C. lia. }
    apply (dT_conseq _ (dbud (B + BUD_W)) _ (fun _ => dbud (B + BUD_W)));
      [| intros d Ed; subst d; eapply dbud_mono; [exact Bc| unfold BUD_W; lia]| auto].
    destruct (deflatePending14_m ds') as [[x1 x2] x3].
    eapply (dT_bind _ _ _ (fun _ => dbud (B + BUD_W)));
      [apply dT_hstore_bnd; intros z' ds'' Ehs; injection Ehs as <- <-; exact BND| intros ?].
    kb_tail.
  Qed.

  

  Lemma kb_op13 : forall B, BUD_F <= B ->
    dT (fun d => dbud B d /\ PSd d /\ SB d) (ZS 13) (fun _ => dbud (B + BUD_W)).
  Proof.
    intros B HB. assert (H0 : 0 <= B) by (unfold BUD_F in HB; lia).
    cbn [z_stepD_all]. unfold op_def_reset_r2, znote. cbv zeta.
    eapply dT_bind; [apply (dT_want_def_ps B H0)| intros w]. cbv beta.
    destruct w as [[[[slot hn] z] ds]|]; cbn [WB WP].
    2: { apply (dT_conseq _ (dbud (B + BUD_W)) _ (fun _ => dbud (B + BUD_W)));
           [| intros d [[Bd _] _]; eapply dbud_mono; [exact Bd| unfold BUD_W; lia]| auto].
         kb_tail. }
     
    apply (dT_conseq _ (fun d => dbud (B + BUD_W) d /\ sp3 ds <= B) _ (fun _ => dbud (B + BUD_W)));
      [| intros d [[Bd _] [Wb _]]; split; [eapply dbud_mono; [exact Bd| unfold BUD_W; lia]| exact Wb]| auto].
    apply dT_pre_and. intros WBw.
    assert (BND : forall ds' zr, Api14.deflateReset14_m ds (mkZCall [] 0 z) = (ds', zr) -> sp3 ds' <= B + BUD_W).
    { intros ds' zr E. pose proof (reset14_sp3 ds (mkZCall [] 0 z)) as R. rewrite E in R. cbn [fst] in R. unfold BUD_W. lia. }
    destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [ds' zr] eqn:E. cbv beta iota zeta.
    eapply (dT_bind _ _ _ (fun _ => dbud (B + BUD_W)));
      [apply dT_hstore_bnd; intros z' ds'' Ehs; injection Ehs as <- <-; exact (BND _ _ eq_refl)| intros ?].
    kb_tail.
  Qed.
End Push.
