(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateParamsWritesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflatePrimeBodyA DeflateParamsCellsA DeflateParamsWritesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Q := DeflatePrimeBodyA.
Module P := DeflateParamsCellsA.
Module LK := ArmLocalKitSA.

Section Pair.
Context {rc:runConstT}.
Definition state (b:bv 8) F FB R d s m c sv hw p q :=
  fpA F R /\ MemInvAc LR HP AI (arm_ctxA F FB) R d s m c /\ Q.frame09 F FB sv hw m /\
  LK.dfk_rest2A FB 416 20 52 3 m /\ P.loc FB m p q /\ P.shp FB m b.
Definition frame := state P.open_byte.

Lemma split_state F FB R d s m c sv hw : Q.st09c LR HP AI F FB R d s m c sv hw ->
  exists p q, state P.poison F FB R d s m c sv hw p q.
Proof.
  intros (fp & inv & h & fk). destruct (P.fake_open FB m fk) as (p&q&rest&loc&sh).
  exists p,q. exact (conj fp (conj inv (conj h (conj rest (conj loc sh))))).
Qed.

Lemma join_state F FB R d s m c sv hw p q : state P.poison F FB R d s m c sv hw p q ->
  Q.st09c LR HP AI F FB R d s m c sv hw.
Proof.
  intros (fp & inv & h & rest & loc & sh). exact (conj fp (conj inv (conj h (P.fake_close FB m p q rest loc sh)))).
Qed.

Lemma edit resv b b' F FB R d s m m' c sv hw p q p' q' W :
  Q.ctx09 resv F FB sv -> state b F FB R d s m c sv hw p q ->
  Forall (fun iv => (FB+416 <= fst iv /\ snd iv <= FB+416+20) \/
                    (shadow_of FB+52 <= fst iv /\ snd iv <= shadow_of FB+52+3)) W ->
  disjoint_from W (FB+420) 12 -> disjoint_from W (shadow_of FB+53) 1 ->
  munch W m m' -> munch (DriverAstrDeflateParamsWritesAU.writes FB) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
  rw_cells psegsAUS m' (FB+416) [C4 p'] -> rw_cells psegsAUS m' (FB+432) [C4 q'] ->
  rw_cells psegsAUS m' (shadow_of FB+52) [C1 b'] -> rw_cells psegsAUS m' (shadow_of FB+54) [C1 b'] ->
  state b' F FB R d s m' c sv hw p' q' /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.
Proof.
  intros (ok & top & fake & len & reserve) (fp & inv & ((lo & mid & realframe) & hn) & rest & (gap & _ & middle & _) & _ & pad & _)
     within gap_clear pad_clear mu wide wm mi x y sx sy.
  destruct (DriverAstrDeflateParamsWritesAU.store F FB R d s c sv lo mid m m' hw ok top fake len inv realframe (proj1 rest) hn wide wm mi)
     as (inv' & realframe' & hdr & hn' & kept).
  split;[|exact kept]. refine (conj fp (conj inv' (conj (conj (ex_intro _ lo (ex_intro _ mid realframe')) hn') (conj _ (conj _ _))))).
  - exact (LK.dfk_rest2A_munchA FB 416 20 52 3 m m' W rest mu wm fake P.span_ok within).
  - exists gap;split;[exact x|]. split;[|exact y]. eapply rw_cells_transport;[exact middle|exact mu|exact wm|exact gap_clear].
  - split;[exact sx|]. split;[|exact sy]. eapply rw_cells_transport;[exact pad|exact mu|exact wm|exact pad_clear].
Qed.

Lemma bounds FB (fake:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024)) :
  0 <= FB /\ FB+512 <= 2^64 /\ 0 <= shadow_of FB /\ shadow_of FB+64 <= 2^64 /\
    (shadow_of FB+64<=FB \/ FB+512<=shadow_of FB).
Proof.
  pose proof (LK.arm_slot_numA FB fake) as (a&b&c&d). pose proof (LK.fk_bandsLK FB fake) as e.
  pose proof (ltac:(vm_compute;easy):0<=AddrAUS.img_hi). lia.
Qed.

Ltac by_ranges := match goal with H:(_ \/ _) |- _ => clear - H end; cbn [disjoint_from cells_size csize]; intuition lia.
Local Ltac within_ranges := apply Forall_forall; intros iv hin; clear - hin; cbn [In] in hin;
  repeat destruct hin as [<-|hin]; try contradiction; cbn [fst snd]; first [left;lia|right;lia].
Local Ltac edit_munch rs moved := lazymatch type of moved with munch ?ws _ _ => eapply edit with (resv:=rs) (W:=ws) end.
Local Ltac widen mu := let address := fresh "address" in intros address outer; apply mu; clear - outer; cbn [DriverAstrDeflateParamsWritesAU.writes outside] in *;intuition lia.
Local Ltac subset_rng H := eapply ExecF.rng_sub;[exact H|lia|lia].
Local Ltac mi_from inv :=
  let MI:=fresh "mi" in let h:=fresh "h" in
  pose proof inv as (? & ? & ? & h);
  destruct h as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _); exact MI.

Variable resv : list (Z*Z).
#[local] Abbreviation ctx09 := (Q.ctx09 resv).
#[local] Abbreviation st09c := (Q.st09c LR HP AI).
#[local] Abbreviation IN09 := frame.

Lemma open_scope : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word),
    ctx09 F FB sv -> st09c F FB RNG d s m c sv hw ->
    exists (b58 b60 : bv 8) (w1 w2 : word),
      0 <= FB /\ FB + 512 <= 2^64 /\ 0 <= shadow_of FB /\ shadow_of FB + 64 <= 2^64
      /\ (shadow_of FB + 64 <= FB \/ FB + 512 <= shadow_of FB) /\ mem_inv psegsAUS m
      /\ rw_cells psegsAUS m (shadow_of FB + 52) [C1 b58] /\ rw_cells psegsAUS m (FB + 416) [C4 w1]
      /\ rw_cells psegsAUS m (shadow_of FB + 54) [C1 b60] /\ rw_cells psegsAUS m (FB + 432) [C4 w2]
      /\ rng RNG (shadow_of FB + 52) 1 /\ rng RNG (FB + 416) 4 /\ rng RNG (shadow_of FB + 54) 1 /\ rng RNG (FB + 432) 4
      /\ forall m1 : mem,
           munch [(shadow_of FB + 52, shadow_of FB + 53); (FB + 416, FB + 420); (shadow_of FB + 54, shadow_of FB + 55);
                  (FB + 432, FB + 436)] m m1 ->
           wmono psegsAUS m m1 -> mem_inv psegsAUS m1 ->
           rw_cells psegsAUS m1 (shadow_of FB + 52) [C1 (Z_to_bv 8 4)] -> rw_cells psegsAUS m1 (FB + 416) [C4 (wz 0)] ->
           rw_cells psegsAUS m1 (shadow_of FB + 54) [C1 (Z_to_bv 8 4)] -> rw_cells psegsAUS m1 (FB + 432) [C4 (wz 0)] ->
           IN09 F FB RNG d s m1 c sv hw (wz 0) (wz 0) /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m1.
Proof.
  intros F FB R d s m c sv hw ctx plain. destruct (split_state _ _ _ _ _ _ _ _ _ plain) as (p & q & old).
  pose proof ctx as (ok & top & fake & len & reserve).
  pose proof old as (fp & inv & real & rest & (gap & a & mid & z) & sa & pad & sz).
  pose proof (bounds FB fake) as (fb0 & fb1 & sh0 & sh1 & apart).
  destruct (LK.arm_slot_rngA LR HP AI F FB R d s m c 416 20 52 3 P.span_ok fp inv) as (dr & sr).
  exists P.poison,P.poison,p,q. do 5 (split;[assumption|]). split;[mi_from inv|].
  do 4 (split;[assumption|]). split;[subset_rng sr|]. split;[subset_rng dr|]. split;[subset_rng sr|]. split;[subset_rng dr|].
  intros m' mu wm mi sx x sy y.
  edit_munch resv mu;[exact ctx|exact old|within_ranges|by_ranges|by_ranges|exact mu|widen mu|exact wm|exact mi|exact x|exact y|exact sx|exact sy].
Qed.

Lemma close_scope : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw p q : word),
    ctx09 F FB sv -> IN09 F FB RNG d s m c sv hw p q ->
    exists b58 b60 : bv 8,
      0 <= shadow_of FB /\ shadow_of FB + 64 <= 2^64 /\ mem_inv psegsAUS m
      /\ rw_cells psegsAUS m (shadow_of FB + 52) [C1 b58] /\ rw_cells psegsAUS m (shadow_of FB + 54) [C1 b60]
      /\ rng RNG (shadow_of FB + 52) 1 /\ rng RNG (shadow_of FB + 54) 1
      /\ forall m1 : mem,
           munch [(shadow_of FB + 52, shadow_of FB + 53); (shadow_of FB + 54, shadow_of FB + 55)] m m1 ->
           wmono psegsAUS m m1 -> mem_inv psegsAUS m1 ->
           rw_cells psegsAUS m1 (shadow_of FB + 52) [C1 (Z_to_bv 8 (-8))] ->
           rw_cells psegsAUS m1 (shadow_of FB + 54) [C1 (Z_to_bv 8 (-8))] ->
           st09c F FB RNG d s m1 c sv hw /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m1.
Proof.
  intros F FB R d s m c sv hw p q ctx old.
  pose proof ctx as (ok & top & fake & len & reserve).
  pose proof old as (fp & inv & real & rest & (gap & a & mid & z) & sa & pad & sz).
  pose proof (bounds FB fake) as (fb0 & fb1 & sh0 & sh1 & apart).
  destruct (LK.arm_slot_rngA LR HP AI F FB R d s m c 416 20 52 3 P.span_ok fp inv) as (dr & sr).
  exists P.open_byte,P.open_byte. do 2 (split;[assumption|]). split;[mi_from inv|].
  do 2 (split;[assumption|]). split;[subset_rng sr|]. split;[subset_rng sr|]. intros m' mu wm mi sx sy.
  cut (state P.poison F FB R d s m' c sv hw p q /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m').
  { intros [new kept];split;[eapply join_state;exact new|exact kept]. }
  edit_munch resv mu;[exact ctx|exact old|within_ranges|by_ranges|by_ranges|exact mu|widen mu|exact wm|exact mi| | |exact sx|exact sy].
  - eapply rw_cells_transport;[exact a|exact mu|exact wm|by_ranges].
  - eapply rw_cells_transport;[exact z|exact mu|exact wm|by_ranges].
Qed.

Lemma inside_scope : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw p q : word),
    ctx09 F FB sv -> IN09 F FB RNG d s m c sv hw p q ->
    mem_inv psegsAUS m /\ fpA F RNG /\ 0 <= FB /\ FB + 512 <= 2^64
    /\ rw_cells psegsAUS m (FB + 416) [C4 p] /\ rw_cells psegsAUS m (FB + 432) [C4 q]
    /\ rng RNG (FB + 416) 4 /\ rng RNG (FB + 432) 4
    /\ rw_cells psegsAUS m (ac_s1 F + 112) [C8 hw]
    /\ forall m1 : mem,
         munch [(FB + 416, FB + 420); (FB + 432, FB + 436)] m m1 -> wmono psegsAUS m m1 -> mem_inv psegsAUS m1 ->
         rw_cells psegsAUS m1 (FB + 416) [C4 (wz 0)] -> rw_cells psegsAUS m1 (FB + 432) [C4 (wz 0)] ->
         IN09 F FB RNG d s m1 c sv hw (wz 0) (wz 0) /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m1.
Proof.
  intros F FB R d s m c sv hw p q ctx old.
  pose proof ctx as (ok & top & fake & len & reserve).
  pose proof old as (fp & inv & (real & hn) & rest & (gap & a & mid & z) & sa & pad & sz).
  pose proof (bounds FB fake) as (fb0 & fb1 & sh0 & sh1 & apart).
  destruct (LK.arm_slot_rngA LR HP AI F FB R d s m c 416 20 52 3 P.span_ok fp inv) as (dr & sr).
  split;[mi_from inv|]. do 5 (split;[assumption|]). split;[subset_rng dr|]. split;[subset_rng dr|]. split;[exact hn|].
  intros m' mu wm mi x y.
  edit_munch resv mu;[exact ctx|exact old|within_ranges|by_ranges|by_ranges|exact mu|widen mu|exact wm|exact mi|exact x|exact y| | ].
  - eapply rw_cells_transport;[exact sa|exact mu|exact wm|by_ranges].
  - eapply rw_cells_transport;[exact sz|exact mu|exact wm|by_ranges].
Qed.
End Pair.
