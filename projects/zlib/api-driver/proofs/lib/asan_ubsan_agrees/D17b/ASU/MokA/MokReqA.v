                                                                                                                        
                                              
                                                                                                                    
                                
                                                                                                      
                                                                                                                       
                                                                                                                     
                                                                                                                     
                           
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanCtrl AsanCtrlProps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import OwnA J3CapSites.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DState ArmSpec CapsD RSimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicA MokCapsA.
Import ListNotations.
Open Scope Z_scope.

                                
Definition RQ_MAX : Z := 67108864.
                                                                                             
Definition lsec1 (n : Z) : Z := if is_primary n then 0 else sec_map_size n.
Definition lsecA (X : list (aptr * Z)) : Z := fold_right (fun b acc => lsec1 (snd b) + acc) 0 X.
                                                                                                                   
Definition SEC_LIVE : Z := 2147483648.

Definition REQOK_A (X : list (aptr * Z)) (n : Z) : Prop :=
  prim_sizesA X + prim_bytes n <= PRIM_CAP_A /\ Z.of_nat (length X) + 1 <= CNT_CAP_A /\ 1 <= n <= RQ_MAX
  /\ lsecA X + lsec1 n <= SEC_LIVE.

                                                                                                                       
              
                                                                                                                       
Definition zsumf {A} (g : Z -> Z) (l : list (A * Z)) : Z := fold_right (fun b acc => g (snd b) + acc) 0 l.

Lemma zsumf_app {A} (g : Z -> Z) (l1 l2 : list (A * Z)) : zsumf g (l1 ++ l2) = zsumf g l1 + zsumf g l2.
Proof. induction l1 as [|b l1 IH]; cbn [app]; unfold zsumf in *; cbn [fold_right]; [lia| rewrite IH; lia]. Qed.

Lemma zsumf_perm {A} (g : Z -> Z) (l l' : list (A * Z)) : Permutation l l' -> zsumf g l = zsumf g l'.
Proof. intros HP. induction HP; unfold zsumf in *; cbn [fold_right] in *; lia. Qed.

Lemma zsumf_nonneg {A} (g : Z -> Z) (l : list (A * Z)) : (forall b, In b l -> 0 <= g (snd b)) -> 0 <= zsumf g l.
Proof.
  induction l as [|b l IH]; intros H; unfold zsumf in *; cbn [fold_right]; [lia|].
  pose proof (H b (or_introl eq_refl)). pose proof (IH (fun b' Hb' => H b' (or_intror Hb'))). lia.
Qed.

Lemma zsumf_le {A} (g g' : Z -> Z) (l : list (A * Z)) : (forall b, In b l -> g (snd b) <= g' (snd b)) ->
  zsumf g l <= zsumf g' l.
Proof.
  induction l as [|b l IH]; intros H; unfold zsumf in *; cbn [fold_right]; [lia|].
  pose proof (H b (or_introl eq_refl)). pose proof (IH (fun b' Hb' => H b' (or_intror Hb'))). lia.
Qed.

Lemma zsumf_const {A} (k : Z) (g : Z -> Z) (l : list (A * Z)) : (forall b, In b l -> g (snd b) <= k) ->
  zsumf g l <= k * Z.of_nat (length l).
Proof.
  induction l as [|b l IH]; intros H; unfold zsumf in *; cbn [fold_right length]; [lia|].
  pose proof (H b (or_introl eq_refl)). pose proof (IH (fun b' Hb' => H b' (or_intror Hb'))). lia.
Qed.

                                              
Lemma zsumf_sub {A} (g : Z -> Z) (X W L : list (A * Z)) : Permutation (X ++ W) L ->
  (forall b, In b L -> 0 <= g (snd b)) -> zsumf g X <= zsumf g L.
Proof.
  intros HP H. rewrite <- (zsumf_perm g _ _ HP), zsumf_app.
  assert (0 <= zsumf g W); [|lia].
  apply zsumf_nonneg. intros b Hb. apply H. eapply Permutation_in; [exact HP| apply in_or_app; right; exact Hb].
Qed.

Lemma length_sub {A} (X W L : list A) : Permutation (X ++ W) L -> (length X <= length L)%nat.
Proof. intros HP. rewrite <- (Permutation_length HP), length_app. lia. Qed.

                                                                                                                       
                           
                                                                                                                       
Lemma sec_big_A : forall n, 0 <= n -> is_primary n = false -> 64512 < n.
Proof.
  intros n Hn Hp. destruct (Z_lt_dec n 70000) as [L|L]; [|lia].
  rewrite is_primary_iff in Hp by lia. apply Z.leb_gt in Hp. exact Hp.
Qed.

Lemma lsec1_le : forall m, 0 <= m <= 2 ^ 40 -> 0 <= lsec1 m <= 2 * m.
Proof.
  intros m Hm. unfold lsec1. destruct (is_primary m) eqn:Hp; [lia|].
  pose proof (sec_big_A m ltac:(lia) Hp) as B. pose proof (sec_map_size_bounds m ltac:(lia)) as S. lia.
Qed.

Lemma prim_bytes_big : forall m, 64512 < m -> prim_bytes m = 0.
Proof. intros m Hm. unfold prim_bytes. rewrite large_not_primary by exact Hm. reflexivity. Qed.

Lemma pw_le10 : forall j, (j <= 10)%nat -> 1 <= 2 ^ Z.of_nat j <= 1024.
Proof.
  intros j Hj. split.
  - change 1 with (2 ^ 0). apply Z.pow_le_mono_r; lia.
  - change 1024 with (2 ^ 10). apply Z.pow_le_mono_r; lia.
Qed.

                                                                                                                       
                          
                                                                                                                       
Lemma zsumf_one {A} (g : Z -> Z) (b : A) (x : Z) : zsumf g [(b, x)] = g x.
Proof. unfold zsumf. cbn [fold_right snd]. lia. Qed.

                                                                                                                    
Lemma dsl_caps : forall (b : aptr) j (ar lib : list (aptr * Z)) n,
  (j <= 10)%nat ->
  Forall (fun bt => 16 <= snd bt <= 16 + 65536) ar -> zsumf (fun x => x) ar <= 4194304 ->
  Forall (fun bt => 1 <= snd bt <= ArmSpec.LIBREQ_MAX) lib -> Z.of_nat (length lib) <= D17b.ASU.MokA.MokCapsA.LIBROOM ->
  1 <= n <= ArmSpec.LIBREQ_MAX \/ (16 <= n <= 16 + 65536 /\ zsumf (fun x => x) ar + n <= 4194304) ->
  REQOK_A ([(b, 65536 * 2 ^ Z.of_nat j)] ++ ar ++ lib) n.
Proof.
  intros b j ar lib n Hj HA HAs HL HLn Hn.
  pose proof (pw_le10 j Hj) as Pj.
  assert (LIB : D17b.ASU.MokA.MokCapsA.LIBROOM = 90) by reflexivity. rewrite LIB in HLn.
  assert (LR : ArmSpec.LIBREQ_MAX = 8388640) by reflexivity. rewrite LR in HL, Hn.
                                                                                                 
  destruct (cbytes_arena ar HA) as [A1 A2].
  change (cbytes ar) with (zsumf prim_bytes ar) in A1. change (zsum2 ar) with (zsumf (fun x => x) ar) in A1, A2.
  assert (A3 : zsumf lsec1 ar <= zsumf (fun x => 2 * x) ar).
  { apply zsumf_le. intros bt Hbt. rewrite Forall_forall in HA. specialize (HA bt Hbt).
    pose proof (lsec1_le (snd bt) ltac:(lia)). lia. }
  assert (A4 : zsumf (fun x => 2 * x) ar = 2 * zsumf (fun x => x) ar).
  { clear. induction ar as [|bt ar IH]; unfold zsumf in *; cbn [fold_right]; lia. }
  assert (A0 : 0 <= zsumf lsec1 ar).
  { apply zsumf_nonneg. intros bt Hbt. rewrite Forall_forall in HA. specialize (HA bt Hbt).
    pose proof (lsec1_le (snd bt) ltac:(lia)). lia. }
                                                                                                     
  assert (L1 : zsumf prim_bytes lib <= 65536 * Z.of_nat (length lib)).
  { apply zsumf_const. intros bt Hbt. rewrite Forall_forall in HL. specialize (HL bt Hbt).
    pose proof (prim_bytes_le_any (snd bt) ltac:(lia)). lia. }
  assert (L0p : 0 <= zsumf prim_bytes lib).
  { apply zsumf_nonneg. intros bt Hbt. rewrite Forall_forall in HL. specialize (HL bt Hbt).
    pose proof (prim_bytes_le_any (snd bt) ltac:(lia)). lia. }
  assert (L2 : zsumf lsec1 lib <= (2 * 8388640) * Z.of_nat (length lib)).
  { apply zsumf_const. intros bt Hbt. rewrite Forall_forall in HL. specialize (HL bt Hbt).
    pose proof (lsec1_le (snd bt) ltac:(lia)). lia. }
  assert (L0 : 0 <= zsumf lsec1 lib).
  { apply zsumf_nonneg. intros bt Hbt. rewrite Forall_forall in HL. specialize (HL bt Hbt).
    pose proof (lsec1_le (snd bt) ltac:(lia)). lia. }
                         
  assert (B0 : prim_bytes (65536 * 2 ^ Z.of_nat j) = 0) by (apply prim_bytes_big; lia).
  pose proof (lsec1_le (65536 * 2 ^ Z.of_nat j) ltac:(lia)) as B1.
                   
  assert (N0 : 0 <= prim_bytes n <= 65536) by (apply prim_bytes_le_any; lia).
  assert (N1 : 0 <= lsec1 n <= 2 * n) by (apply lsec1_le; lia).
  unfold REQOK_A.
  change (prim_sizesA ([(b, 65536 * 2 ^ Z.of_nat j)] ++ ar ++ lib))
    with (zsumf prim_bytes ([(b, 65536 * 2 ^ Z.of_nat j)] ++ ar ++ lib)).
  change (lsecA ([(b, 65536 * 2 ^ Z.of_nat j)] ++ ar ++ lib))
    with (zsumf lsec1 ([(b, 65536 * 2 ^ Z.of_nat j)] ++ ar ++ lib)).
  rewrite !zsumf_app, !zsumf_one, !length_app. cbn [length].
  unfold PRIM_CAP_A, CNT_CAP_A, RQ_MAX, SEC_LIVE. lia.
Qed.

                                                          
Lemma reqok_sub : forall (X W L : list (aptr * Z)) n, Permutation (X ++ W) L ->
  (forall bt, In bt L -> 1 <= snd bt <= 2 ^ 40) -> REQOK_A L n -> REQOK_A X n.
Proof.
  intros X W L n HP HS (R1 & R2 & R3 & R4).
  assert (Np : forall bt, In bt L -> 0 <= prim_bytes (snd bt)).
  { intros bt Hbt. specialize (HS bt Hbt). pose proof (prim_bytes_le_any (snd bt) ltac:(lia)). lia. }
  assert (Nl : forall bt, In bt L -> 0 <= lsec1 (snd bt)).
  { intros bt Hbt. specialize (HS bt Hbt). pose proof (lsec1_le (snd bt) ltac:(lia)). lia. }
  pose proof (zsumf_sub prim_bytes X W L HP Np) as S1. pose proof (zsumf_sub lsec1 X W L HP Nl) as S2.
  pose proof (length_sub X W L HP) as S3.
  change (prim_sizesA L) with (zsumf prim_bytes L) in R1. change (lsecA L) with (zsumf lsec1 L) in R4.
  unfold REQOK_A. change (prim_sizesA X) with (zsumf prim_bytes X). change (lsecA X) with (zsumf lsec1 X).
  lia.
Qed.

                                                                            
Lemma caps_groups : forall Xdrv P (d : DState.dstate aptr DslZlib.zt DslZlib.zobj),
  D17b.ASU.MokA.MokCapsA.capsp Xdrv P d ->
  exists b j, (j <= 10)%nat /\ D17b.ASU.MokA.MokLogicA.dblocks Xdrv d = [(b, 65536 * 2 ^ Z.of_nat j)] ++ DState.d_arena d
                                                            ++ map snd (DState.d_blocks d)
    /\ Forall (fun bt => 16 <= snd bt <= 16 + 65536) (DState.d_arena d)
    /\ zsumf (fun x => x) (DState.d_arena d) <= 4194304
    /\ zsumf (fun x => x) (DState.d_arena d) = DState.d_live d
    /\ Forall (fun bt => 1 <= snd bt <= ArmSpec.LIBREQ_MAX) (map snd (DState.d_blocks d)).
Proof.
  intros Xdrv P d C. destruct C as [_ _ Csz _ _ _ _ (HA & HLv & HLm) (b & j & -> & Hj)].
  exists b, j. split; [exact Hj|]. split; [reflexivity|]. split; [exact HA|].
  assert (E : zsumf (fun x => x) (DState.d_arena d) = DState.d_live d) by (rewrite HLv; reflexivity).
  split; [rewrite E; exact HLm|]. split; [exact E|].
  rewrite Forall_forall in Csz |- *. intros bt Hbt. apply in_map_iff in Hbt as (x & <- & Hx). exact (Csz x Hx).
Qed.

                                                        
Lemma groups_sizes : forall (b : aptr) j (ar lib : list (aptr * Z)), (j <= 10)%nat ->
  Forall (fun bt => 16 <= snd bt <= 16 + 65536) ar -> Forall (fun bt => 1 <= snd bt <= ArmSpec.LIBREQ_MAX) lib ->
  forall bt, In bt ([(b, 65536 * 2 ^ Z.of_nat j)] ++ ar ++ lib) -> 1 <= snd bt <= 2 ^ 40.
Proof.
  intros b j ar lib Hj HA HL bt Hbt. pose proof (pw_le10 j Hj) as Pj.
  assert (LR : ArmSpec.LIBREQ_MAX = 8388640) by reflexivity. rewrite LR in HL.
  rewrite Forall_forall in HA, HL.
  apply in_app_or in Hbt as [Hbt|Hbt]; [destruct Hbt as [<-|[]]; cbn [snd]; lia|].
  apply in_app_or in Hbt as [Hbt|Hbt]; [specialize (HA bt Hbt); lia| specialize (HL bt Hbt); lia].
Qed.

                                                                                                                       
                                  
                                                                                                                       
                                                                                                   
Theorem req_drv_A : REQOK_A [] 65536 /\ forall b j, (j < 10)%nat ->
  REQOK_A [(b, 65536 * 2 ^ Z.of_nat j)] (65536 * 2 ^ Z.of_nat (S j)).
Proof.
  split.
  - unfold REQOK_A. cbn [prim_sizesA lsecA fold_right length].
    rewrite (prim_bytes_big 65536) by lia. pose proof (lsec1_le 65536 ltac:(lia)).
    unfold PRIM_CAP_A, CNT_CAP_A, RQ_MAX, SEC_LIVE. lia.
  - intros b j Hj. pose proof (pw_le10 j ltac:(lia)) as Pj.
    assert (E : 2 ^ Z.of_nat (S j) = 2 * 2 ^ Z.of_nat j) by (rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; lia).
    assert (J9 : 2 ^ Z.of_nat j <= 512).
    { change 512 with (2 ^ 9). apply Z.pow_le_mono_r; lia. }
    rewrite E. unfold REQOK_A. cbn [prim_sizesA lsecA fold_right length snd].
    rewrite (prim_bytes_big (65536 * 2 ^ Z.of_nat j)) by lia. rewrite (prim_bytes_big (65536 * (2 * 2 ^ Z.of_nat j))) by lia.
    pose proof (lsec1_le (65536 * 2 ^ Z.of_nat j) ltac:(lia)). pose proof (lsec1_le (65536 * (2 * 2 ^ Z.of_nat j)) ltac:(lia)).
    unfold PRIM_CAP_A, CNT_CAP_A, RQ_MAX, SEC_LIVE. lia.
Qed.

                                                                                                    
Theorem req_room_A : D17b.ASU.MokA.MokCapsA.REQ_ROOM REQOK_A.
Proof.
  intros Xdrv P d Y X n C HY HL Hn (W & HW).
  destruct (caps_groups Xdrv P d C) as (b & j & Hj & ED & HA & HAs & _ & HB).
  rewrite ED in HW. rewrite <- !app_assoc in HW.
  assert (HBY : Forall (fun bt => 1 <= snd bt <= ArmSpec.LIBREQ_MAX) (map snd (DState.d_blocks d) ++ Y))
    by (apply Forall_app; split; [exact HB| exact HY]).
  pose proof (dsl_caps b j (DState.d_arena d) (map snd (DState.d_blocks d) ++ Y) n Hj HA HAs HBY
                ltac:(rewrite length_app, length_map; lia) (or_introl Hn)) as R.
  exact (reqok_sub X W _ n HW (groups_sizes b j _ _ Hj HA HBY) R).
Qed.

                                                                  
Theorem req_arena_A : D17b.ASU.MokA.MokCapsA.REQ_ARENA REQOK_A.
Proof.
  intros Xdrv P d X n C HLn Hn Hlive HX.
  destruct (caps_groups Xdrv P d C) as (b & j & Hj & ED & HA & HAs & HE & HB).
  rewrite ED in HX.
  assert (HN : 1 <= 16 + n <= ArmSpec.LIBREQ_MAX
               \/ (16 <= 16 + n <= 16 + 65536 /\ zsumf (fun x => x) (DState.d_arena d) + (16 + n) <= 4194304))
    by (right; split; [lia| rewrite HE, Z.add_assoc; exact Hlive]).
  pose proof (dsl_caps b j (DState.d_arena d) (map snd (DState.d_blocks d)) (16 + n) Hj HA HAs HB
                ltac:(rewrite length_map; exact HLn) HN) as R.
  apply (reqok_sub X [] ([(b, 65536 * 2 ^ Z.of_nat j)] ++ DState.d_arena d ++ map snd (DState.d_blocks d)) (16 + n));
    [rewrite app_nil_r; exact HX| exact (groups_sizes b j _ _ Hj HA HB)| exact R].
Qed.
