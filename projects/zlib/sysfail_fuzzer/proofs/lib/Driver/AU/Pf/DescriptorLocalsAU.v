(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerFrameContextAU.
From LinuxProcessSemantics.LinuxProcessSem Require State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serU32A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ser_gz_kind_SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerGeometryAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ser_gz_kind_SAU.
Module G := ser_gz_kind_SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DescriptorQueryAU SerializerGzipCellsAU SerializerGeometryAU SerializerStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
Module Geo := SerializerGeometryAU.
Module State := SerializerStateAU.
Lemma writable_byte m m' a b : AddrAUS.img_hi<=a -> rw_cells psegsAUS m a [C1 b] ->
  wmono psegsAUS m m' -> exists b', rw_cells psegsAUS m' a [C1 b'].
Proof.
  intros IMG [_ W] MO. pose proof (wr_at_transport _ _ _ _ _ W MO) as W'.
  destruct W' as (A & E & B). specialize (B 0 ltac:(change (0<=0<1);lia)) as B0. rewrite Z.add_0_r in B0.
  destruct (SerializerGzipCellsAU.heap_byte m' a ltac:(change (AddrAUS.img_hi<=a<2^64);change (a+1<=2^64) in E;lia) B0) as (v & RD).
  exists v. split;[split;[exact (conj I I)|]|].
  - split;[exact A|]. split;[exact E|]. intros [|i] K;[change (mrd psegsAUS m' (wa (a+0))=Some v);rewrite Z.add_0_r;exact RD|cbn in K;lia].
  - exact (conj A (conj E B)).
Qed.
Lemma low_byte m a n : rw_cells psegsAUS m a [C4 (wz n)] -> rw_cells psegsAUS m a [C1 (Z_to_bv 8 n)].
Proof.
  intro C. pose proof C as [[_ B] W]. split.
  - split;[exact (conj I I)|]. destruct B as (A & E & R). split;[exact A|]. split;[change (a+1<=2^64);change (a+4<=2^64) in E;lia|].
    intros [|i] K;[|cbn in K;lia]. specialize (R 0%nat ltac:(change (0<4)%nat;lia)).
    change (mrd psegsAUS m (wa (a+0)) = Some (Z_to_bv 8 (bv_unsigned (wz n)))) in R.
    change (mrd psegsAUS m (wa (a+0)) = Some (Z_to_bv 8 n)). rewrite R. f_equal. apply bv_eq.
    rewrite !Z_to_bv_unsigned. unfold bv_wrap,bv_modulus. change ((n mod 18446744073709551616) mod 256 = n mod 256). Z.div_mod_to_equations; lia.
  - destruct W as (A & E & R). split;[exact A|]. split;[change (a+1<=2^64);change (a+4<=2^64) in E;lia|]. intros i K; apply R. change (0<=i<4);change (0<=i<1) in K;lia.
Qed.
Lemma scells_preserved D m m' S s : A_serU32A.scellsA m S s -> munch D m m' -> wmono psegsAUS m m' ->
  disjoint_from D S 20 -> A_serU32A.scellsA m' S s.
Proof. unfold A_serU32A.scellsA. intros. eapply rw_cells_transport; eassumption. Qed.
Definition locals f sp info m :=
  rw_cells psegsAUS m (sp+16) [C8 (wz (f+240))] /\ rw_cells psegsAUS m (sp+24) [C8 (wz (f+256))] /\
  DescriptorQueryAU.info_cells f info m.
Definition touches SPF f S a b :=
  (f+32<=a /\ b<=f+81) \/ (shadow_of f<=a /\ b<=shadow_of f+64) \/
  (SPF-176<=a /\ b<=SPF-160) \/ (S<=a /\ b<=S+20).
Lemma touches_ranges SPF f S D : Forall (fun p:Z*Z=>touches SPF f S (fst p) (snd p)) D ->
 Forall (fun p:Z*Z=>Geo.ranges SPF f S (fst p) (snd p)) D.
Proof. apply Forall_impl. intros [a b] H. unfold touches,Geo.ranges in *;cbn [fst snd] in *;lia. Qed.
Section Locals.
Context {rc:runConstT}.
Variables (AI:AMalloc_iface.AMallocIface) (L:ABase.alayout)(st:AsanCtrl.astate)(LB:list ABase.ablock)
  (R:footprint)(SPF f S lo W:Z)(m0:mem)(hdr:word)(sav:list cell)(info:option (Z*Z*Z)).
Let sp:=SPF + -160.
Let q:=shadow_of f.
Let BL:=fb f::LB.
Let win:=Geo.child L SPF S lo.
Let state:=State.frame AI L st LB R SPF f S lo W m0 hdr sav.
Definition current s m := state s m /\ locals f sp info m.
Hypothesis NS : Z.of_nat (cells_size sav)=104.
Hypothesis F64 : f mod 64=0.
Hypothesis GE : Geo.geom SPF f S lo W.
Hypothesis PROT : Geo.protect L LB SPF f S lo.
Lemma stable_raw D m m' : locals f sp info m ->
 munch D m m' -> wmono psegsAUS m m' -> Forall (fun p:Z*Z=>touches SPF f S (fst p) (snd p)) D -> locals f sp info m'.
Proof.
 intros (P & Q & O) MU WM F.
 assert (away : forall a n, (forall l u, touches SPF f S l u -> a+n<=l \/ u<=a) -> disjoint_from D a n).
 { intros a n C. clear MU. induction F as [|[l u] t X _ IH];[exact I|]. split;[exact (C l u X)|exact IH]. }
 Ltac keep_cell MU WM away := eapply rw_cells_transport;[eassumption|exact MU|exact WM|]; apply away; intros l u T;
    cbn [cells_size csize Nat.add]; clear - T GE; unfold Geo.geom,G.gz_geom_data in GE; unfold touches in T;try unfold sp in *;lia.
 split;[keep_cell MU WM away|]. split;[keep_cell MU WM away|]. destruct info as [[[off fl] cx]|];[|exact I]. destruct O as (O & FL & CL).
 split;[keep_cell MU WM away|]. split;keep_cell MU WM away.
Qed.
Lemma raw D m m' s s' : current s m -> munch D m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
 A_serU32A.scellsA m' S s' -> Forall (fun p:Z*Z=>touches SPF f S (fst p) (snd p)) D -> current s' m'.
Proof. intros [K SL] MU WM MI X C. split;[eapply State.raw; first [eassumption|exact (touches_ranges _ _ _ _ C)]|eapply stable_raw;eassumption]. Qed.
Lemma child m m' s s' : current s m -> State.scalar AI L st LB R SPF f S lo W s' m' ->
 munch win m m' -> wmono psegsAUS m m' -> FrameA.fk_keep BL m m' -> current s' m'.
Proof.
 intros [K (P & Q & O)] PT MU WM FK. pose proof (State.scalar_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K) as PS.
 split.
 - eapply State.child_step; eassumption.
 - Ltac kept_cell s PS MU FK := eapply State.child_cell with (SPF:=SPF)(f:=f)(s:=s)(sav:=sav); [exact F64|exact GE|exact PS|eassumption|exact MU|exact FK|
     cbn [cells_size csize Nat.add];unfold sp;lia].
   split;[kept_cell s PS MU FK|]. split;[kept_cell s PS MU FK|]. destruct info as [[[off fl] cx]|];[|exact I]. destruct O as (O & FL & CL).
   split;[kept_cell s PS MU FK|]. split;kept_cell s PS MU FK.
Qed.
End Locals.
