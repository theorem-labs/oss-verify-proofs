(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA SA_A04_walk SA_A04_walk3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateParamsBodyA DeflateParamsCursorA DeflateParamsScopeA
  DeflateParamsOpenA DeflateParamsWriteA DeflateParamsSaveA DeflateParamsStreamA DeflateParamsSelectA DeflateParamsFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmFrameKitSA ArmHsetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABytes F_fwritex_snA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module Q:=DeflateParamsBodyA.
Module O:=DeflateParamsOpenA.
Module Rep:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.
Module Native:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdDeflRepA.
Section Bound.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Definition bounded F FB R d s m sv hw slot pv so oc outl w40 w56 p q :=
  exists c z ds n,
    DeflateParamsScopeA.frame F FB R d s m c sv hw p q /\ Q.held04 d slot z ds n /\ nthN slot (pws c) 0=pv /\
    0<so<2^64 /\ rw_cells psegsAS m SA4_SCOUT [C8 (wz so)] /\ (oc<=Q.CAPN04)%N /\ 0<=zlength outl<=Z.of_N oc /\
    Native.zs_cursorsA m pv 0 0 (so+zlength outl) (Z.of_N oc-zlength outl) /\
    rw_cells psegsAS m so [CB (length outl) (to_bytes outl)] /\
    rw_cells psegsAS m (ac_s1 F+40) (O.saved pv w40 (wz (Z.of_N oc)) w56 (wz (pv+32))) /\ Forall (fun b=>0<=b<256) outl.
#[local] Abbreviation ctx04 := (Q.ctx04 resv).
#[local] Abbreviation OPA04 := O.enabled.
#[local] Abbreviation OPB04 := bounded.
#[local] Abbreviation CAPN04 := Q.CAPN04.
#[local] Abbreviation IN04 := DeflateParamsScopeA.frame.
Theorem set_capacity : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (hw : word) (slot : N) (pv so : Z) (w40 w48 w56 w80 : word),
    ctx04 F FB sv -> dinv d -> OPA04 F FB RNG d s m sv hw slot pv so w40 w48 w56 w80 ->
    exists j32 : word,
      zsblk4 (ac_s1 F) pv /\ mem_inv psegsAS m
      /\ rw_cells psegsAS m (pv + 32) [C4 j32]
      /\ rw_cells psegsAS m (ac_s1 F + 40)
           [C8 w40; C8 w48; C8 w56; C8 (wz (Z.shiftr (pv + 24) 3 + SHB)); C8 (wz (pv + 24)); C8 w80]
      /\ u8ro psegsAS m (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0]
      /\ rng RNG pv 40 /\ rng RNG (Z.shiftr pv 3 + SHB) 14 /\ rng RNG (ac_s1 F + 40) 48
      /\ forall (m1 : mem) (ocv : Z) (oc : N),
           ocv = Z.of_N oc -> (oc <= CAPN04)%N ->
           munch [(ac_s1 F + 40, ac_s1 F + 88); (pv + 32, pv + 36)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
           rw_cells psegsAS m1 (pv + 32) [C4 (wz ocv)] ->
           rw_cells psegsAS m1 (ac_s1 F + 40)
             [C8 w40; C8 (wz ocv); C8 w56; C8 (wz (Z.shiftr (pv + 24) 3 + SHB)); C8 (wz (pv + 24)); C8 (wz (pv + 32))] ->
           OPB04 F FB RNG d s m1 sv hw slot pv so oc [] w40 w56 (wz 0) (wz 0)
           /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1.
Proof.
  intros F FB R d s m sv hw slot pv so w40 w48 w56 w80 ctx di
    (c & z & ds & n & old & held & ptr & out & global & ci & co & saves).
  destruct (DeflateParamsCursorA.open_fields resv F FB R d s m c sv hw slot z ds n pv ctx old held ptr)
    as (w0 & w8 & w24 & ao & a40 & a48 & a56 & a64 & a72 & a80 & geom & mi & f0 & f24 & f32 & real & shadow & rg & sr & rr).
  exists ao. split;[exact geom|]. split;[exact mi|]. split;[exact f32|]. split;[exact saves|].
  split;[apply shadow;lia|]. split;[exact rg|]. split;[exact sr|]. split;[exact rr|].
  intros m' ocv oc -> cap mu mono mi' set saves'.
  pose proof ctx as (ok & top & fake & len & reserve).
  pose proof ok as (_ & floor & depth & ceil & _).
  pose proof old as (fp & inv & ((lo & mid & df) & hn) & _). pose proof geom as (_ & _ & _ & _ & _ & apart & _).
  pose proof (proj1 (ArmFrameKitSA.arm_site_ofSA F FB ok fake)) as site.
  pose proof held as (small & member).
  destruct (DeflateParamsStreamA.stream (arm_ctxA F FB) R d s m c slot z ds n pv inv small member ptr)
    as (la & lb & er & hs & hp & a & size & opened & hr & rep & inla & base & span & (block & _ & under & _) & dr & _).
  pose proof (DeflateParamsStreamA.Base.ablk_lin _ _ block) as (img & _). unfold DeflateParamsStreamA.Base.AIMG_HI in img.
  unfold SA_DS_FRAME in top. unfold ARM_STACK_A in depth.
  set (W:=[(ac_s1 F+40,ac_s1 F+88);(pv+32,pv+36)]) in *.
  assert (inside:Forall (fun iv:Z*Z => fst iv<snd iv /\ ((forall a,fst iv<=a<snd iv -> Rep.cur_ivlA pv a) \/
      (ac_lo (arm_ctxA F FB)<=fst iv /\ snd iv<=ac_sp (arm_ctxA F FB)))) W).
  { apply Forall_forall. intros iv member'. cbn [W In] in member'. destruct member' as [<-|[<-|[]]];cbn [fst snd];split;try lia.
    - right. change (ac_lo F<=ac_s1 F+40 /\ ac_s1 F+88<=ac_sp F);lia.
    - left. unfold Rep.cur_ivlA;intros;lia. }
  assert (g':rw_cells psegsAS m' SA4_SCOUT [C8 (wz so)]).
  { assert (address:SA4_SCOUT+8<=AddrAS.img_hi) by (vm_compute;easy). pose proof (@ATOP_lo rc). unfold ATOP_MIN in *.
    eapply rw_cells_transport;[exact global|exact mu|exact mono|]. cbn [W disjoint_from cells_size csize];repeat split;try exact I;lia. }
  assert (ci':rw_cells psegsAS m' pv [C8 (wz 0);C4 (wz 0)]) by
    (eapply rw_cells_transport;[exact ci|exact mu|exact mono|cbn [W disjoint_from cells_size csize];repeat split;try exact I;lia]).
  assert (co':rw_cells psegsAS m' (pv+24) [C8 (wz so)]) by
    (eapply rw_cells_transport;[exact co|exact mu|exact mono|cbn [W disjoint_from cells_size csize];repeat split;try exact I;lia]).
  apply (proj1 (ABytes.rw_cells_app psegsAS m' pv [C8 (wz 0)] [C4 (wz 0)])) in ci' as [ni ai].
  assert (curs:Native.zs_cursorsA m' pv 0 0 so (Z.of_N oc)) by
    (split;[change (rw_cells psegsAS m' (pv+0) [C8 (wz 0)]);rewrite Z.add_0_r;exact ni|exact (conj ai (conj co' set))]).
  assert (cw:exists ni ai no ao,Rep.zs_curwA m' pv ni ai no ao) by (do 4 eexists;exact curs).
  destruct (DeflateParamsWriteA.cursors (arm_ctxA F FB) R d s m m' c slot z ds n pv W site inv di small member ptr mu mono mi' inside cw) as [inv' keep].
  set (words:=[w40;wz (Z.of_N oc);w56;wz (Z.shiftr (pv+24) 3+SHB);wz (pv+24);wz (pv+32)]).
  assert (lenz: Z.of_nat (length sv)=13) by (rewrite len;reflexivity).
  destruct (DeflateParamsSaveA.real_frame F FB m m' lo mid sv hw W words df hn eq_refl mu mono) as (lo' & df' & hn');
    [cbn [W disjoint_from];repeat split;try exact I;lia
    |cbn [W disjoint_from];repeat split;try exact I;lia
    |rewrite lenz;cbn [W disjoint_from];repeat split;try exact I;lia
    |cbn [W disjoint_from];repeat split;try exact I;lia
    |exact saves'|].
  split;[|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmHsetSA.presFA_winArmHS;exact keep].
  exists c,z,ds,n. split;[eapply (DeflateParamsSaveA.fake_frame resv);[exact ctx|exact old|exact inv'|exact keep|now exists lo',mid|exact hn']|].
  split;[exact held|]. split;[exact ptr|]. split;[exact out|]. split;[exact g'|]. split;[exact cap|]. change (zlength (@nil Z)) with 0.
  split;[lia|]. rewrite Z.add_0_r,Z.sub_0_r. split;[exact curs|]. split;[apply F_fwritex_snA.rw_cells_CB0A;lia|exact (conj saves' (Forall_nil _))].
Qed.
Theorem report_cells : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (hw : word) (slot : N) (pv so : Z) (oc : N) (outl : list Z) (w56 p q : word),
    ctx04 F FB sv -> OPB04 F FB RNG d s m sv hw slot pv so oc outl (wz (SA4_SCOUT + 124)) w56 p q ->
    exists sor : Z,
      zsblk4 (ac_s1 F) pv /\ 0 <= sor < 2 ^ 64 /\ mem_inv psegsAS m
      /\ 0 <= Z.of_N oc - zlength outl <= Z.of_N oc
      /\ (zlength outl <= 0 -> outl = []) /\ (outl = [] -> zlength outl <= 0)
      /\ rw_cells psegsAS m (pv + 32) [C4 (wz (Z.of_N oc - zlength outl))]
      /\ rw_cells psegsAS m (ac_s1 F + 40)
           [C8 (wz (SA4_SCOUT + 124)); C8 (wz (Z.of_N oc)); C8 w56; C8 (wz (Z.shiftr (pv + 24) 3 + SHB));
            C8 (wz (pv + 24)); C8 (wz (pv + 32))]
      /\ rw_cells psegsAS m SA4_SCOUT [C8 (wz sor)]
      /\ u8ro psegsAS m (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0]
      /\ rng RNG pv 40 /\ rng RNG (Z.shiftr pv 3 + SHB) 14 /\ rng RNG (ac_s1 F + 40) 48 /\ rng RNG SA4_SCOUT 8.
Proof.
  intros F FB R d s m sv hw slot pv so oc outl w56 p q ctx
    (c & z & ds & n & old & held & ptr & out & global & cap & bound & curs & bytes & saved & typed).
  destruct (DeflateParamsCursorA.open_fields resv F FB R d s m c sv hw slot z ds n pv ctx old held ptr)
    as (w0 & w8 & w24 & ao & a40 & a48 & a56 & a64 & a72 & a80 & geom & mi & f0 & f24 & f32 & real & shadow & rg & sr & rr).
  destruct (DeflateParamsSelectA.output_pointer resv F FB R d s m c sv hw p q ctx old) as (so' & _ & _ & _ & global_range & _).
  exists so. split;[exact geom|]. split;[lia|]. split;[exact mi|]. split;[lia|]. split.
  - destruct outl;[reflexivity|unfold zlength;cbn;lia].
  - split;[intros ->;reflexivity|]. split;[exact (proj2 (proj2 (proj2 curs)))|]. split;[exact saved|]. split;[exact global|].
    split;[apply shadow;lia|]. exact (conj rg (conj sr (conj rr global_range))).
Qed.
Theorem finish : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (hw : word) (slot : N) (pv so : Z) (oc : N) (outl : list Z) (w40 w56 p q : word),
    ctx04 F FB sv -> dinv d -> OPB04 F FB RNG d s m sv hw slot pv so oc outl w40 w56 p q ->
    exists j24 j32 : word,
      zsblk4 (ac_s1 F) pv /\ mem_inv psegsAS m
      /\ rw_cells psegsAS m (pv + 24) [C8 j24] /\ rw_cells psegsAS m (pv + 32) [C4 j32]
      /\ rw_cells psegsAS m (ac_s1 F + 40)
           [C8 w40; C8 (wz (Z.of_N oc)); C8 w56; C8 (wz (Z.shiftr (pv + 24) 3 + SHB)); C8 (wz (pv + 24));
            C8 (wz (pv + 32))]
      /\ u8ro psegsAS m (Z.shiftr (pv + 24) 3 + SHB) [Z_to_bv 8 0]
      /\ u8ro psegsAS m (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0]
      /\ rng RNG pv 40 /\ rng RNG (Z.shiftr pv 3 + SHB) 14 /\ rng RNG (ac_s1 F + 40) 48
      /\ forall m1 : mem,
           munch [(pv + 24, pv + 32); (pv + 32, pv + 36)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
           rw_cells psegsAS m1 (pv + 24) [C8 (wz 0)] -> rw_cells psegsAS m1 (pv + 32) [C4 (wz 0)] ->
           exists c : vmc, IN04 F FB RNG d s m1 c sv hw p q /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1.
Proof.
  intros F FB R d s m sv hw slot pv so oc outl w40 w56 p q ctx di
    (c & z & ds & n & old & held & ptr & out & global & cap & bound & (ni & ai & no & ao) & bytes & saved & typed).
  destruct (DeflateParamsCursorA.open_fields resv F FB R d s m c sv hw slot z ds n pv ctx old held ptr)
    as (w0 & w8 & w24 & w32 & a40 & a48 & a56 & a64 & a72 & a80 & geom & mi & f0 & f24 & f32 & real & shadow & rg & sr & rr).
  exists (wz (so+zlength outl)),(wz (Z.of_N oc-zlength outl)).
  split;[exact geom|]. split;[exact mi|]. split;[exact no|]. split;[exact ao|]. split;[exact saved|].
  split;[apply shadow;lia|]. split;[apply shadow;lia|]. split;[exact rg|]. split;[exact sr|]. split;[exact rr|].
  intros m' mu mono mi' set_no set_ao. pose proof old as (fp & inv & _). pose proof held as (small & member).
  pose proof ctx as (ok & top & fake & _). pose proof ok as (_ & floor & depth & _).
  pose proof (proj1 (ArmFrameKitSA.arm_site_ofSA F FB ok fake)) as site.
  destruct (DeflateParamsStreamA.stream (arm_ctxA F FB) R d s m c slot z ds n pv inv small member ptr)
    as (la & lb & er & hs & hp & a & size & opened & hr & rep & inla & base & span & (block & _ & under & _) & dr & _).
  set (W:=[(pv+24,pv+32);(pv+32,pv+36)]) in *.
  assert (inside:Forall (fun iv:Z*Z => fst iv<snd iv /\ ((forall a,fst iv<=a<snd iv -> Rep.cur_ivlA pv a) \/
      (ac_lo (arm_ctxA F FB)<=fst iv /\ snd iv<=ac_sp (arm_ctxA F FB)))) W).
  { apply Forall_forall. intros iv member'. cbn [W In] in member'. destruct member' as [<-|[<-|[]]];
    cbn [fst snd];split;[lia|left;unfold Rep.cur_ivlA;intros;lia|lia|left;unfold Rep.cur_ivlA;intros;lia]. }
  assert (cw:exists ni ai no ao,Rep.zs_curwA m' pv ni ai no ao).
  { exists (wz 0),(wz 0),(wz 0),(wz 0). split;[|split];try (eapply rw_cells_transport;[first [exact ni|exact ai]|exact mu|exact mono|
    cbn [W disjoint_from cells_size csize];repeat split;try exact I;lia]);exact (conj set_no set_ao). }
  destruct (DeflateParamsWriteA.cursors (arm_ctxA F FB) R d s m m' c slot z ds n pv W site inv di small member ptr mu mono mi' inside cw) as [inv' keep].
  assert (same:forall x,ac_s1 F<=x<2^64 -> m' (Mem.wa x)=m (Mem.wa x)).
  { intros x X. apply mu. pose proof (@ATOP_lo rc). unfold ATOP_MIN,ARM_STACK_A,SA_DS_FRAME in *.
    rewrite Mem.wa_unsigned by lia. cbn [W outside];intuition lia. }
  exists c. split;[exact (DeflateParamsFrameA.vm_after resv _ F FB R R d d s s m m' c c sv hw p q ctx old fp inv' keep same)|].
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmHsetSA.presFA_winArmHS;exact keep.
Qed.
End Bound.
