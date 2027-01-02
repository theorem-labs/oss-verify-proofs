(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA SA_A04_walk3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateParamsBodyA DeflateParamsScopeA DeflateParamsCursorA
  DeflateParamsWriteA DeflateParamsSaveA DeflateParamsStreamA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmFrameKitSA ArmHsetSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module P:=DeflateParamsBodyA.
Module Rep:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.
Section Open.
Context {rc:runConstT}.
Definition saved pv w40 w48 w56 w80 := [C8 w40;C8 w48;C8 w56;C8 (wz (Z.shiftr (pv+24) 3+SHB));C8 (wz (pv+24));C8 w80].
Definition enabled F FB R d s m sv hw slot pv so w40 w48 w56 w80 :=
  exists c z ds n,
    DeflateParamsScopeA.frame F FB R d s m c sv hw (wz 0) (wz 0) /\ P.held04 d slot z ds n /\ nthN slot (pws c) 0=pv /\
    0<so<2^64 /\ rw_cells psegsAS m SA_A04_walk.SA4_SCOUT [C8 (wz so)] /\
    rw_cells psegsAS m pv [C8 (wz 0);C4 (wz 0)] /\ rw_cells psegsAS m (pv+24) [C8 (wz so)] /\
    rw_cells psegsAS m (ac_s1 F+40) (saved pv w40 w48 w56 w80).
Variable resv:list (Z*Z).
Theorem prepare : forall F FB R d s m c sv hw slot z ds n pv so,
    P.ctx04 resv F FB sv -> dinv d -> DeflateParamsScopeA.frame F FB R d s m c sv hw (wz 0) (wz 0) ->
    P.held04 d slot z ds n -> nthN slot (pws c) 0=pv -> 0<pv<2^64 -> 0<so<2^64 ->
    rw_cells psegsAS m SA_A04_walk.SA4_SCOUT [C8 (wz so)] ->
    exists (w0 w8 w24 w40 w48 w56 w64 w72 w80 : word),
      zsblk4 (ac_s1 F) pv /\ mem_inv psegsAS m /\ rw_cells psegsAS m pv [C8 w0;C4 w8] /\ rw_cells psegsAS m (pv+24) [C8 w24] /\
      rw_cells psegsAS m (ac_s1 F+40) [C8 w40;C8 w48;C8 w56;C8 w64;C8 w72;C8 w80] /\
      u8ro psegsAS m (Z.shiftr pv 3+SHB) [Z_to_bv 8 0] /\ u8ro psegsAS m (Z.shiftr (pv+8) 3+SHB) [Z_to_bv 8 0] /\
      u8ro psegsAS m (Z.shiftr (pv+24) 3+SHB) [Z_to_bv 8 0] /\ rng R pv 40 /\ rng R (Z.shiftr pv 3+SHB) 14 /\ rng R (ac_s1 F+40) 48 /\
      forall m' t1w t2w,
         munch [(pv,pv+12);(pv+24,pv+32);(ac_s1 F+40,ac_s1 F+88)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
         rw_cells psegsAS m' pv [C8 (wz 0);C4 (wz 0)] -> rw_cells psegsAS m' (pv+24) [C8 (wz so)] ->
         rw_cells psegsAS m' (ac_s1 F+40) (saved pv t1w w48 t2w w80) ->
         enabled F FB R d s m' sv hw slot pv so t1w w48 t2w w80 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.
Proof.
  intros F FB R d s m c sv hw slot z ds n pv so ctx di old held ptr pos out sc.
  destruct (DeflateParamsCursorA.open_fields resv F FB R d s m c sv hw slot z ds n pv ctx old held ptr)
    as (w0 & w8 & w24 & ao & w40 & w48 & w56 & w64 & w72 & w80 & geometry & mi & f0 & f24 & f32 & real & shadow & rg & sr & rr).
  exists w0,w8,w24,w40,w48,w56,w64,w72,w80. do 5 (split;[assumption|]).
  split;[replace pv with (pv+0) at 1 by lia; apply shadow;lia|]. split;[apply shadow;lia|]. split;[apply shadow;lia|].
  split;[exact rg|]. split;[exact sr|]. split;[exact rr|].
  intros m' t1w t2w mu wm mi' ci co sv'.
  pose proof old as (fp & inv & ((lo & mid & df) & hn) & _).
  pose proof ctx as (ok & top & fake & len & reserve).
  destruct (ArmFrameKitSA.arm_site_ofSA F FB ok fake) as (site & _).
  pose proof ok as (_ & floor & depth & ceil & bound & _).
  unfold SA_DS_FRAME in top. unfold ARM_STACK_A in depth.
  pose proof geometry as (_ & _ & _ & _ & _ & split_heap & _).
  set (W:=[(pv,pv+12);(pv+24,pv+32);(ac_s1 F+40,ac_s1 F+88)]) in *.
  assert (inside:Forall (fun iv:Z*Z => fst iv<snd iv /\ ((forall a,fst iv<=a<snd iv -> Rep.cur_ivlA pv a) \/
        (ac_lo (arm_ctxA F FB)<=fst iv /\ snd iv<=ac_sp (arm_ctxA F FB)))) W).
  { apply Forall_forall. intros iv member. cbn [W In] in member. destruct member as [<-|[<-|[<-|none]]];[| | |contradiction];cbn [fst snd];split;try lia.
    - left. unfold Rep.cur_ivlA. intros;lia.
    - left. unfold Rep.cur_ivlA. intros;lia.
    - right. change (ac_lo F<=ac_s1 F+40 /\ ac_s1 F+88<=ac_sp F);lia. }
  assert (ao':rw_cells psegsAS m' (pv+32) [C4 ao]).
  { eapply rw_cells_transport;[exact f32|exact mu|exact wm|]. cbn [W disjoint_from cells_size csize];repeat split;try exact I;lia. }
  apply (proj1 (ABytes.rw_cells_app psegsAS m' pv [C8 (wz 0)] [C4 (wz 0)])) in ci as [ni ai].
  assert (cursors:exists ni ai no ao,Rep.zs_curwA m' pv ni ai no ao).
  { exists (wz 0),(wz 0),(wz so),ao. split;[rewrite Z.add_0_r;exact ni|]. exact (conj ai (conj co ao')). }
  destruct held as [small slot_member].
  destruct (DeflateParamsWriteA.cursors (arm_ctxA F FB) R d s m m' c slot z ds n pv W site inv di small slot_member ptr mu wm mi' inside cursors) as [inv' keep].
  set (ws:=[t1w;w48;t2w;wz (Z.shiftr (pv+24) 3+SHB);wz (pv+24);w80]).
  assert (lenz:Z.of_nat (length sv)=13) by (rewrite len;reflexivity).
  destruct (DeflateParamsSaveA.real_frame F FB m m' lo mid sv hw W ws df hn eq_refl mu wm) as (lo' & df' & hn');
    [cbn [W disjoint_from];repeat split;try exact I;lia
    |cbn [W disjoint_from];repeat split;try exact I;lia
    |rewrite lenz;cbn [W disjoint_from];repeat split;try exact I;lia
    |cbn [W disjoint_from];repeat split;try exact I;lia
    |exact sv'|].
  assert (sc':rw_cells psegsAS m' SA_A04_walk.SA4_SCOUT [C8 (wz so)]).
  { destruct (DeflateParamsStreamA.stream (arm_ctxA F FB) R d s m c slot z ds n pv inv small slot_member ptr)
       as (la & lb & er & ha & p & a & k & _ & _ & _ & _ & base & size & (blk & _ & _) & _).
    pose proof (DeflateParamsStreamA.Base.ablk_lin _ _ blk) as (img & _ & _). unfold DeflateParamsStreamA.Base.AIMG_HI in img.
    assert (address : SA_A04_walk.SA4_SCOUT+8<=AddrAS.img_hi) by (vm_compute;easy).
    pose proof (@ATOP_lo rc). unfold ATOP_MIN in *.
    eapply rw_cells_transport;[exact sc|exact mu|exact wm|]. cbn [W disjoint_from cells_size csize];repeat split;try exact I;lia. }
  split;[|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmHsetSA.presFA_winArmHS;exact keep].
  exists c,z,ds,n. split;[eapply (DeflateParamsSaveA.fake_frame resv);[exact ctx|exact old|exact inv'|exact keep|now exists lo',mid|exact hn']|].
  split;[exact (conj small slot_member)|]. split;[exact ptr|]. split;[exact out|]. split;[exact sc'|].
  split;[apply (proj2 (ABytes.rw_cells_app psegsAS m' pv [C8 (wz 0)] [C4 (wz 0)]));exact (conj ni ai)|exact (conj co sv')].
Qed.
End Open.
