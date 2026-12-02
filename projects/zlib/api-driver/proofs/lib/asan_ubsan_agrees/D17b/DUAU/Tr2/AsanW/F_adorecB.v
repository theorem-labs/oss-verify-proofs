(*                      (                        , owner; split                             ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/F_adorecB.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                                (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; FrameShA is NOT ported to AU (                     ): its Require is re-pointed to the placed AU D17b.DUAU.Tr2.AsanW ARepFrame, AU's     home of shad_div (same statement and proof;                       ). REVIEW-HEX 0x10007fff8000 / 0x7FFFFF800000 / 0x7fff7000: ASan shadow-layout constants (shadow offset 0x7fff8000, kHighMemBeg 0x10007fff8000, and the bounds derived from them; the same mapping on the AU runtime), kept with             rows as the DUA text's; REVIEW-DEC: 65536 =         (the image floor on AU as on DUA, or a size) and 1048576 = 2^20 are values, unchanged. VALUE CORRECTION (the AU build,       ;                        ): the RELRO page's shadow block, written in the DUA text as Z.shiftr (d_configuration_table - 736) 3 + 0x7fff8000 (.. + 1024; on ASan configuration_table - 736 lies in the RELRO page, seg2_lo + 0x300), is AU ARepFrame's rt3_hulls block (addr! (ASHOFF + AddrAU.seg2_lo / 8)) (.. + 1024): on AU configuration_table lies at seg2_lo + 0xd80, so the DUA spelling names another range (4 occurrence(s)). The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(* reloc14 28cf19556d24fe252336cffeb5cfb00f *)
(* mmap-port (W4's free-list piece (b),          ; from pc-inflate's state partd/zi/envz45 AsanW/ADorecB.v         ,
   whose lemma busy_of_uniqB is copied here; its r6-form statements are ARecycleS r6's lcd_retB / lcd_stmtA /
   qcrp_stmtA): THE PROOFS of
   ADorecS.prim_stepA (QuarantineCallback::Recycle on a primary entry, from W5p) and ADorecS.batch_stepA
   (LocalCache::Deallocate on a batch slot, from W6). Each takes DREC, hands W5p / W6 their premises out of AREP / ASec /
   arng / qentry_ok, and rebuilds DREC at cache_dealloc_st from their continuation. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr RunConst ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg AProto ABase ABytes ARep ARepQ AHeapP ASec ASecFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ALayout ARepFrame ARepKit ARecycleS ADorecS ASecFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require F_aensure FsKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrlSt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (*                addr! for the RELRO shadow block (as ADorecD) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARepFrame.   (*               (   , as ARefillP): shad_div, which 11-15 took from ARepFrame *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.

(** a busy entry is the one busy_of finds at its key, when the class's busy slots are distinct (pc-inflate) *)
Lemma busy_of_uniqB : forall X b, In b (x_busy X) -> List.NoDup (busy_slots X (xb_class b)) ->
  busy_of X (xb_class b) (xb_slot b) = Some b.
Proof.
  intros [cls l] b. unfold busy_of, busy_slots. cbn [x_busy]. induction l as [|y l IH]; intros HI ND; [destruct HI|].
  cbn [List.find]. destruct HI as [<- | HI].
  - rewrite !Z.eqb_refl. reflexivity.
  - destruct ((xb_class y =? xb_class b) && (xb_slot y =? xb_slot b)) eqn:E.
    + exfalso. apply andb_prop in E as [E1 E2]. apply Z.eqb_eq in E1, E2.
      cbn [List.filter] in ND. rewrite E1, Z.eqb_refl in ND. cbn [List.map] in ND. inversion ND as [|x xs NI ND']; subst.
      apply NI. rewrite E2. apply in_map. apply filter_In. split; [exact HI| apply Z.eqb_refl].
    + apply IH; [exact HI|]. cbn [List.filter] in ND.
      destruct (xb_class y =? xb_class b); [cbn [List.map] in ND; inversion ND; assumption| exact ND].
Qed.

(** ** the state after a dealloc *)
Lemma cds_keep : forall st c, a_cinit st = true ->
  let st' := AsanCtrlSt.cache_dealloc_st st c in
     a_space_beg st' = a_space_beg st /\ a_ptr_array st' = a_ptr_array st /\ a_nres st' = a_nres st
  /\ a_nsec st' = a_nsec st /\ a_cinit st' = true /\ a_live st' = a_live st /\ a_next st' = a_next st
  /\ a_qloc st' = a_qloc st /\ a_qglob st' = a_qglob st
  /\ (forall c', c' <> c -> get_cls st' c' = get_cls st c')
  /\ c_mapped_user (get_cls st' c) = c_mapped_user (get_cls st c)
  /\ c_allocated_user (get_cls st' c) = c_allocated_user (get_cls st c).
Proof.
  intros st c CI. cbv zeta. unfold AsanCtrlSt.cache_dealloc_st. unfold init_cache. rewrite CI. cbv zeta.
  destruct (c_count (get_cls st c) =? max_count st c); [unfold AsanCtrlSt.ensure_st; cbv zeta; destruct (_ <=? _)|].
  all: repeat split; try reflexivity.
  all: first [ intros c' NE; rewrite !get_cls_put_cls_ne by exact NE; reflexivity
             | rewrite !get_cls_put_cls_eq; reflexivity
             | cbn [a_cinit put_cls set_cls]; exact CI ].
Qed.

(** the dealloc class's record after it *)
Lemma cds_cls : forall st c, a_cinit st = true ->
  let r := get_cls st c in let mc := max_count st c in
  let r' := get_cls (AsanCtrlSt.cache_dealloc_st st c) c in
     c_mapped_user r' = c_mapped_user r /\ c_allocated_user r' = c_allocated_user r
  /\ (c_count r <> mc -> c_num_freed r' = c_num_freed r /\ c_mapped_free_array r' = c_mapped_free_array r
                         /\ c_count r' = c_count r + 1)
  /\ (c_count r = mc -> c_num_freed r' = c_num_freed r + mc / 2 /\ c_count r' = mc - mc / 2 + 1
                       /\ c_mapped_free_array r' = (if (c_num_freed r + mc / 2) * 4 <=? c_mapped_free_array r
                                                   then c_mapped_free_array r
                                                   else rup ((c_num_freed r + mc / 2) * 4) K_FREEARR_MAP)).
Proof.
  intros st c CI. cbv zeta. unfold AsanCtrlSt.cache_dealloc_st. unfold init_cache. rewrite CI. cbv zeta.
  destruct (Z.eqb_spec (c_count (get_cls st c)) (max_count st c)) as [E|E].
  - unfold AsanCtrlSt.ensure_st. cbv zeta.
    destruct ((c_num_freed (get_cls st c) + max_count st c / 2) * 4 <=? c_mapped_free_array (get_cls st c)) eqn:EB.
    + rewrite !get_cls_put_cls_eq. cbn.
      split; [reflexivity| split; [reflexivity| split; [intros; contradiction|]]]. intros _. rewrite E. lia.
    + rewrite !get_cls_put_cls_eq. cbn.
      split; [reflexivity| split; [reflexivity| split; [intros; contradiction|]]]. intros _. rewrite E. lia.
  - rewrite get_cls_put_cls_eq. cbn.
    split; [reflexivity| split; [reflexivity| split; [intros _; lia| intros; contradiction]]].
Qed.

(** ** the representation's well-formedness after the dealloc *)
Lemma filter_perm_g : forall {A} (f : A -> bool) l l', Permutation l l' ->
  Permutation (List.filter f l) (List.filter f l').
Proof.
  intros A f l l' P. induction P as [| x l l' P IH | x y l | l l' l'' P1 IH1 P2 IH2]; cbn [List.filter].
  - constructor.
  - destruct (f x); [apply perm_skip|]; exact IH.
  - destruct (f x), (f y); try apply perm_swap; apply Permutation_refl.
  - eapply perm_trans; eassumption.
Qed.
Lemma busy_slots_out : forall X X' b rest c, Permutation (x_busy X) (b :: rest) -> x_busy X' = rest ->
  Permutation (busy_slots X c) (if xb_class b =? c then xb_slot b :: busy_slots X' c else busy_slots X' c).
Proof.
  intros X X' b rest c P E. unfold busy_slots. rewrite E.
  pose proof (filter_perm_g (fun b0 => xb_class b0 =? c) _ _ P) as P2. cbn [List.filter] in P2.
  destruct (xb_class b =? c); apply (Permutation_map xb_slot) in P2; exact P2.
Qed.
Lemma perm_spill : forall {A} (T D B : list A) (k : A), Permutation ((T ++ D) ++ k :: B) (D ++ (T ++ [k]) ++ B).
Proof.
  intros A T D B k. rewrite <- !app_assoc. cbn [app]. rewrite !app_assoc.
  apply Permutation_app_tail. apply Permutation_app_comm.
Qed.
Lemma rup_le : forall x a M, 0 < a -> x <= M -> M mod a = 0 -> rup x a <= M.
Proof.
  intros x a M A XM MM. unfold rup.
  assert (Mk : M = a * (M / a)) by (apply Z_div_exact_full_2; lia).
  assert (Q : (x + a - 1) / a < M / a + 1) by (apply Z.div_lt_upper_bound; lia).
  nia.
Qed.
Lemma rup_ge : forall x a, 0 < a -> x <= rup x a /\ rup x a mod a = 0.
Proof. intros x a A. unfold rup. split; [Z.div_mod_to_equations; nia| apply Z.mod_mul; lia]. Qed.

Lemma awf_after_dealloc : forall L st X X' b rest,
  awf L st X -> a_cinit st = true -> Permutation (x_busy X) (b :: rest) ->
  (xb_st b = BQuar \/ xb_st b = BBatch) ->
  4 * (c_num_freed (get_cls st (xb_class b)) + max_count st (xb_class b) / 2) <= K_FREEARR_MAX ->
  let c := xb_class b in let xc := xc_cache (x_cls X c) in
  let cnt := c_count (get_cls st c) in let mc := max_count st c in
  ((cnt < mc /\ X' = x_cache_set (x_busy_set X rest) c (xc ++ [xb_slot b]))
   \/ (cnt = mc /\ X' = x_cache_set (x_free_app (x_busy_set X rest) c (skipn (Z.to_nat (cnt - mc / 2)) xc)) c
                                    (firstn (Z.to_nat (cnt - mc / 2)) xc ++ [xb_slot b]))) ->
  awf L (AsanCtrlSt.cache_dealloc_st st c) X'.
Proof.
  intros L st X X' b rest AWF CI P BS NFB. cbv zeta. intros XC.
  pose proof (cds_keep st (xb_class b) CI) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12).
  cbv zeta in *.
  pose proof (cds_cls st (xb_class b) CI) as (C1 & C2 & C3 & C4). cbv zeta in C1, C2, C3, C4.
  destruct AWF as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10 & W11 & W12).
  assert (INB : In b (x_busy X)) by (eapply Permutation_in; [apply Permutation_sym; exact P| left; reflexivity]).
  assert (EB : x_busy X' = rest) by (destruct XC as [(_ & ->)|(_ & ->)]; reflexivity).
  assert (ECL : forall c', c' <> xb_class b -> x_cls X' c' = x_cls X c').
  { intros c' NE. destruct XC as [(_ & ->)|(_ & ->)]; cbn [x_cls x_cache_set x_free_app x_busy_set];
      rewrite (proj2 (Z.eqb_neq _ _) NE); reflexivity. }
  assert (MCE : forall c', max_count (AsanCtrlSt.cache_dealloc_st st (xb_class b)) c' = max_count st c')
    by (intros c'; unfold max_count; rewrite K5, CI; reflexivity).
  assert (INR : forall b', In b' rest -> In b' (x_busy X))
    by (intros b' I; eapply Permutation_in; [apply Permutation_sym; exact P| right; exact I]).
  destruct (W8 b INB) as (HCB & _).
  refine (conj _ (conj _ (conj W3 (conj W4 (conj W5 (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))))).
  - rewrite K1. exact W1.
  - rewrite K2. exact W2.
  - intros c' HC'. cbv zeta. rewrite MCE. unfold ndist.
    pose proof (busy_slots_out X X' b rest c' P EB) as BSP.
    destruct (Z.eq_dec c' (xb_class b)) as [-> | NE].
    + rewrite Z.eqb_refl in BSP. rewrite C1, C2.
      destruct (W6 (xb_class b) HC') as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12).
      destruct XC as [(LT & EX) | (EQ & EX)].
      * destruct (C3 ltac:(clear - LT; lia)) as (D1 & D2 & D3). rewrite D1, D2, D3.
        subst X'. cbn [x_cls x_cache_set x_busy_set]. rewrite Z.eqb_refl. cbn [xc_free xc_cache].
        assert (PN : Permutation (xc_free (x_cls X (xb_class b)) ++ xc_cache (x_cls X (xb_class b)) ++ busy_slots X (xb_class b))
                       (xc_free (x_cls X (xb_class b)) ++ (xc_cache (x_cls X (xb_class b)) ++ [xb_slot b])
                          ++ busy_slots (x_cache_set (x_busy_set X rest) (xb_class b)
                                           (xc_cache (x_cls X (xb_class b)) ++ [xb_slot b])) (xb_class b))).
        { apply Permutation_app_head. rewrite <- app_assoc. apply Permutation_app_head. exact BSP. }
        refine (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj A7 (conj A8 (conj _ (conj _ (conj _ _))))))))))).
        -- rewrite length_app. cbn [length]. clear - A9. lia.
        -- clear - LT A10. lia.
        -- eapply Permutation_NoDup; [exact PN| exact A11].
        -- intros k IN. apply A12. eapply Permutation_in; [apply Permutation_sym; exact PN| exact IN].
      * destruct (C4 EQ) as (D1 & D2 & D3). rewrite D1, D2, D3.
        subst X'. cbn [x_cls x_cache_set x_free_app x_busy_set]. rewrite !Z.eqb_refl. cbn [xc_free xc_cache].
        set (xcc := xc_cache (x_cls X (xb_class b))) in *. set (nn := Z.to_nat (c_count (get_cls st (xb_class b))
                                                                              - max_count st (xb_class b) / 2)) in *.
        assert (MC2 : 2 <= max_count st (xb_class b)) by (clear - CI; unfold max_count; rewrite CI; unfold max_cached; lia).
        assert (LX : length xcc = Z.to_nat (max_count st (xb_class b))) by (clear - A9 EQ MC2; lia).
        assert (PN : Permutation (xc_free (x_cls X (xb_class b)) ++ xcc ++ busy_slots X (xb_class b))
                       ((xc_free (x_cls X (xb_class b)) ++ skipn nn xcc) ++ (firstn nn xcc ++ [xb_slot b])
                          ++ busy_slots (x_cache_set (x_free_app (x_busy_set X rest) (xb_class b) (skipn nn xcc))
                                           (xb_class b) (firstn nn xcc ++ [xb_slot b])) (xb_class b))).
        { rewrite <- app_assoc. apply Permutation_app_head.
          eapply perm_trans; [apply Permutation_app_head; exact BSP|].
          rewrite <- (firstn_skipn nn xcc) at 1. apply perm_spill. }
        assert (LSK : length (skipn nn xcc) = Z.to_nat (max_count st (xb_class b) / 2))
          by (rewrite length_skipn, LX; unfold nn; clear - EQ MC2; Z.div_mod_to_equations; lia).
        assert (LFI : length (firstn nn xcc) = nn) by (rewrite length_firstn, LX; unfold nn; clear - EQ MC2; lia).
        refine (conj A1 (conj A2 (conj A3 (conj A4 (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))))).
        -- clear - A5 MC2. Z.div_mod_to_equations. lia.
        -- destruct ((c_num_freed (get_cls st (xb_class b)) + max_count st (xb_class b) / 2) * 4
                      <=? c_mapped_free_array (get_cls st (xb_class b))) eqn:EB4.
           ++ apply Z.leb_le in EB4. clear - EB4 A6. lia.
           ++ pose proof (rup_ge ((c_num_freed (get_cls st (xb_class b)) + max_count st (xb_class b) / 2) * 4)
                            K_FREEARR_MAP ltac:(unfold K_FREEARR_MAP; clear - CI; lia)) as (RG1 & _).
              pose proof (rup_le ((c_num_freed (get_cls st (xb_class b)) + max_count st (xb_class b) / 2) * 4)
                            K_FREEARR_MAP K_FREEARR_MAX ltac:(unfold K_FREEARR_MAP; clear - CI; lia) ltac:(clear - NFB; lia)
                            ltac:(unfold K_FREEARR_MAP, K_FREEARR_MAX; reflexivity)) as RG2.
              clear - RG1 RG2. lia.
        -- destruct ((c_num_freed (get_cls st (xb_class b)) + max_count st (xb_class b) / 2) * 4
                      <=? c_mapped_free_array (get_cls st (xb_class b))).
           ++ exact A7.
           ++ apply rup_ge. unfold K_FREEARR_MAP. clear. lia.
        -- rewrite length_app, LSK. rewrite Nat2Z.inj_add. clear - A8 MC2. Z.div_mod_to_equations. lia.
        -- rewrite length_app, LFI. cbn [length]. unfold nn. clear - EQ MC2. Z.div_mod_to_equations. lia.
        -- clear - MC2. Z.div_mod_to_equations. lia.
        -- eapply Permutation_NoDup; [exact PN| exact A11].
        -- intros k IN. apply A12. eapply Permutation_in; [apply Permutation_sym; exact PN| exact IN].
    + rewrite (proj2 (Z.eqb_neq _ _) (fun E => NE (eq_sym E))) in BSP.
      rewrite (K10 c' NE), (ECL c' NE).
      destruct (W6 c' HC') as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12).
      refine (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj A7 (conj A8 (conj A9 (conj A10 (conj _ _))))))))))).
      * eapply Permutation_NoDup; [| exact A11]. apply Permutation_app_head, Permutation_app_head. exact BSP.
      * intros k IN. apply A12. eapply Permutation_in; [| exact IN].
        apply Permutation_app_head, Permutation_app_head, Permutation_sym. exact BSP.
  - intros c' NR. rewrite K10 by (intros E; apply NR; rewrite E; exact HCB). exact (W7 c' NR).
  - intros b' IN. rewrite EB in IN. rewrite K6. exact (W8 b' (INR b' IN)).
  - intros p c0 n0 HL. rewrite K6 in HL. destruct (W9 p c0 n0 HL) as (b' & IN' & BL & BC & BN). exists b'.
    split; [| exact (conj BL (conj BC BN))]. rewrite EB.
    apply (Permutation_in _ P) in IN'. destruct IN' as [<- | IN']; [| exact IN']. exfalso. rewrite BL in BS.
    destruct BS as [BS | BS]; discriminate.
  - intros p ch HL. rewrite K6 in HL. rewrite K7. exact (W10 p ch HL).
  - intros b1 b2 I1 I2 E12 BL. rewrite EB in I1, I2. exact (W11 b1 b2 (INR _ I1) (INR _ I2) E12 BL).
  - intros _. exact K5.
Qed.

(** ** what Deallocate needs, out of AREP *)
Lemma m3_of_arep : forall H L st X m, AREP H L st X m -> F_aensure.m3_cells L m.
Proof.
  intros H L st X m (_ & RT & AI & _ & _ & _ & _ & _ & _ & RT2 & _).
  destruct RT as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19
                  & R20 & R21 & R22 & R23 & R24 & R25 & R26 & R27 & R28).
  destruct AI as (I32 & I48 & I64 & I72 & I112 & I680 & I984 & I40 & I56). destruct RT2 as (S1 & S2 & S3).
  exact (conj (conj R2 (conj R3 (conj R6 (conj R11 (conj R16 (conj R12 R23))))))
              (conj (conj R1 (conj R19 (conj R2 (conj S1 S2))))
                    (conj R13 (conj R14 (conj R24 (conj R25 (conj R28 (conj I32 (conj I40 (conj I48 I56)))))))))).
Qed.

Lemma nodup_range_length : forall (l : list Z) N, List.NoDup l -> Forall (fun k => 0 <= k < N) l ->
  Z.of_nat (length l) <= Z.max 0 N.
Proof.
  intros l N ND FA.
  assert (LE : (length l <= length (map Z.of_nat (List.seq 0 (Z.to_nat N))))%nat).
  { apply NoDup_incl_length; [exact ND|]. intros s IN. rewrite Forall_forall in FA. destruct (FA s IN) as (F1 & F2).
    apply in_map_iff. exists (Z.to_nat s). split; [lia|]. apply in_seq. lia. }
  rewrite length_map, length_seq in LE. lia.
Qed.

Lemma cb8_c8 : forall m A bs, rw_cells asegs m A [CB 8 bs] -> exists w, rw_cells asegs m A [C8 w].
Proof.
  intros m A bs H. change 8%nat with (8 * 1)%nat in H. apply u64arr_of_CB in H. destruct H as (U & LU).
  destruct (words_of_bytes bs) as [|w [|w' ws]] eqn:E; cbn in LU; try lia. exists w.
  destruct U as [B W]. split; [split; [cbn; tauto| exact B]| exact W].
Qed.

Lemma lcd_pre_of_drec : forall H RNG L st X ex m c,
  DREC H RNG L st X ex m -> 1 <= c < K_NUM_CLASSES -> exists sj, lcd_pre RNG L st X c sj m.
Proof.
  intros H RNG L st X ex m c (AR & AS & ARN & RS & CI) HC.
  pose proof (m3_of_arep _ _ _ _ _ AR) as M3.
  destruct AR as (AWF & _ & _ & ATH & CLS & _ & _ & _ & _ & _ & SHA & _).
  destruct ATH as (T1 & T2 & TC & TJ & (sj & USJ & LSJ) & T3168 & TFS & TSH).
  destruct (CLS c HC) as (REG & FA & _ & _). destruct (SHA c HC) as (_ & FAZ).
  pose proof AWF as (W1 & _ & W3 & W4 & W5 & W6 & _).
  destruct (W6 c HC) as (A1 & (A2 & A2b) & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12).
  destruct AS as ((ALO & _) & _).
  destruct ARN as (N1 & N2 & N3 & _ & _ & N6 & _ & _ & _ & N7 & _).
  pose proof (ao_t _ ALO) as (TA1 & TA2 & TA3 & TA4 & TA5). pose proof (ao_ctx _ ALO) as (CA1 & CA2 & CA3 & CA4 & CA5).
  pose proof (aobj_img _ _ (ao_ctx _ ALO) ltac:(lia)) as CIMG.
  pose proof (ad_t_ctx _ ALO) as DTC. pose proof (ad_ctx_res _ ALO) as DCR. pose proof (ad_t_res _ ALO) as DTR.
  pose proof (ao_space _ ALO) as SPR. pose proof (alayout_space _ ALO) as (SP1 & SP2 & SP3 & SP4).
  unfold adisj in DTC, DCR, DTR.
  (* the stats word below the thread's stats: junk at al_t + 2768 (32) *)
  assert (STJ : exists stj, rw_cells asegs m (acache_addr L 0 + 2576) [C8 stj]).
  { apply (junk_split m (al_t L + 2768) 16 16) in TJ; [| lia| lia]. destruct TJ as (_ & TJ).
    apply (junk_split m (al_t L + 2768 + 16) 8 8) in TJ; [| lia| lia]. destruct TJ as ((bs & TJ) & _).
    replace (acache_addr L 0 + 2576) with (al_t L + 2768 + 16) by (unfold acache_addr; lia).
    exact (cb8_c8 _ _ _ TJ). }
  (* free-list length bound: the free slots are distinct and below ndist *)
  assert (NFB : c_num_freed (get_cls st c) <= Z.max 0 (ndist st c)).
  { rewrite <- A8. apply nodup_range_length.
    - apply NoDup_app_remove_r in A11. exact A11.
    - rewrite Forall_forall. intros k INK. apply A12. apply in_app_iff. left. exact INK. }
  pose proof (size_of_class_facts _ HC) as (S1 & S2).
  assert (NDB : ndist st c <= 67108864).
  { unfold ndist. unfold UWIN in A2b. apply Z.div_le_upper_bound; lia. }
  assert (MCB : max_count st c <= 16 /\ 0 < max_count st c).
  { unfold max_count. rewrite CI. unfold max_cached. lia. }
  pose proof (N7 c HC) as N7c. cbv zeta in N7c. destruct N7c as (_ & _ & N7f & _).
  exists sj. unfold lcd_pre. cbv zeta.
  refine (conj CI (conj HC (conj (TC c HC) (conj A9 (conj (proj2 MCB) (conj (proj2 A10) (conj STJ (conj M3 (conj REG
    (conj FA (conj A8 (conj USJ (conj LSJ (conj FAZ (conj W1 (conj _ (conj (proj1 A6) (conj A7 (conj _ (conj SP1 (conj SP2 (conj SP3
    (conj CA4 (conj _ (conj TA4 (conj TA3 (conj _ (conj _ (conj _ (conj N1 (conj _ (conj N2 (conj _ (conj N7f
    (conj CIMG (conj TA5 TA1)))))))))))))))))))))))))))))))))))).
  - clear - A5 A6. lia.
  - unfold K_FREEARR_MAX. clear - NFB NDB MCB A5. Z.div_mod_to_equations. lia.
  - clear - CA3. lia.
  - clear - DTC. lia.
  - unfold K_SPACE_SIZE, K_SPACE_EXTRA. change (2 ^ 37) with 137438953472. clear - DCR SPR. lia.
  - unfold K_SPACE_SIZE, K_SPACE_EXTRA. change (2 ^ 37) with 137438953472. clear - DTR SPR. lia.
  - eapply rng_sub'; [exact N3|]. clear - HC. lia.
  - eapply rng_sub'; [exact N6|]. unfold aregion_info, ARI_STRIDE, K_SPACE_EXTRA, K_NUM_CLASSES in *. clear - HC. lia.
Qed.

(** ** the representation after a dealloc *)

(** what a dealloc may change: the slot, its shadow and Deallocate's ranges (ADorecS.pstep_W is dW at QCR_STK) *)
Definition dW (L : alayout) (c kk : Z) (sp : word) (STK : Z) : list (Z * Z) :=
  (aslot_addr L c kk, aslot_addr L c kk + size_of_class c)
  :: (shad (aslot_addr L c kk), shad (aslot_addr L c kk) + shlen (size_of_class c)) :: lcd_W L c sp STK.

Lemma shad_reg : forall L c d, alayout_ok L -> shad (aregion L c + d) = shad (aregion L c) + d / 8.
Proof.
  intros L c d ALO. apply shad_add. pose proof (aregion_mod L c (ao_space_al L ALO)) as RM.
  clear - RM. Z.div_mod_to_equations. lia.
Qed.

Lemma shad_reg_le : forall L c d n, alayout_ok L -> d mod 8 = 0 -> 0 <= d -> 0 <= n -> d + n <= 3758096384 ->
  shad (aregion L c) <= shad (aregion L c + d) /\ shad (aregion L c + d) + shlen n <= shad (aregion L c) + 469762048.
Proof.
  intros L c d n ALO M D0 N0 B. rewrite shad_reg by exact ALO. rewrite shlen_div. clear - M D0 N0 B.
  Z.div_mod_to_equations. lia.
Qed.

Lemma shad_in_region : forall L c X n, alayout_ok L -> aregion L c <= X -> X + n <= aregion L c + 4294967296 ->
  X mod 8 = 0 -> shad (aregion L c) <= shad X /\ shad X + shlen n <= shad (aregion L c) + 536870912.
Proof.
  intros L c X n ALO H1 H2 M. split; [apply shad_mono; exact H1|].
  replace (shad (aregion L c) + 536870912) with (shad (aregion L c + 4294967296))
    by (rewrite shad_reg by exact ALO; reflexivity).
  apply shad_sep; [exact H2| exact M].
Qed.

Lemma shreg_num : forall L c, alayout_ok L -> 1 <= c < K_NUM_CLASSES ->
  shad (al_res L) <= shad (aregion L c) /\ shad (aregion L c) + 536870912 <= shad (al_res L + 137439023104)
  /\ aregion L c = al_space_beg L + c * 4294967296.
Proof.
  intros L c ALO HC. pose proof (ao_space L ALO) as SP. unfold K_NUM_CLASSES in HC.
  assert (E1 : aregion L c = al_space_beg L + c * 4294967296) by reflexivity.
  split; [apply shad_mono; rewrite E1; clear - SP HC; lia|]. split; [| exact E1].
  replace (shad (aregion L c) + 536870912) with (shad (aregion L c + 4294967296))
    by (rewrite shad_reg by exact ALO; reflexivity).
  apply shad_mono. rewrite E1. clear - SP HC. lia.
Qed.

Lemma shad_regions_sep : forall L c1 c2, alayout_ok L -> c1 <> c2 ->
  shad (aregion L c1) + 536870912 <= shad (aregion L c2) \/ shad (aregion L c2) + 536870912 <= shad (aregion L c1).
Proof.
  intros L c1 c2 ALO NE. destruct (Z.lt_total c1 c2) as [LT|[EQ|GT]]; [left| contradiction| right].
  - replace (shad (aregion L c1) + 536870912) with (shad (aregion L c1 + 4294967296))
      by (rewrite shad_reg by exact ALO; reflexivity).
    apply shad_mono. unfold aregion, K_REGION. clear - LT. nia.
  - replace (shad (aregion L c2) + 536870912) with (shad (aregion L c2 + 4294967296))
      by (rewrite shad_reg by exact ALO; reflexivity).
    apply shad_mono. unfold aregion, K_REGION. clear - GT. nia.
Qed.

Lemma slot_shad_disj : forall L c k1 k2, alayout_ok L -> 1 <= c < K_NUM_CLASSES -> 0 <= k1 -> 0 <= k2 -> k1 <> k2 ->
  shad (aslot_addr L c k1) + shlen (size_of_class c) <= shad (aslot_addr L c k2)
  \/ shad (aslot_addr L c k2) + shlen (size_of_class c) <= shad (aslot_addr L c k1).
Proof.
  intros L c k1 k2 ALO HC H1 H2 NE. pose proof (size_of_class_facts c HC) as (S1 & _).
  pose proof (ao_space_al L ALO) as SAL.
  destruct (slots_disjoint L c k1 k2 H1 H2 NE ltac:(lia)) as [D|D]; [left | right]; apply shad_sep; try exact D.
  - pose proof (slot_aligned L c k1 SAL HC) as AL. clear - AL. Z.div_mod_to_equations. lia.
  - pose proof (slot_aligned L c k2 SAL HC) as AL. clear - AL. Z.div_mod_to_equations. lia.
Qed.

(** the numbers the frames across dW need *)
Lemma dW_num : forall L c kk, alayout_ok L -> 1 <= c < K_NUM_CLASSES ->
  aregion L c <= aslot_addr L c kk -> aslot_addr L c kk + size_of_class c <= afreearr L c ->
  let T := al_t L in let R := al_res L in let A := aslot_addr L c kk in let S := size_of_class c in
     0x10007fff8000 <= R /\ R + 137439023104 <= ATOP /\ ATOP <= 0x7FFFFF800000
  /\ R + 4096 <= al_space_beg L /\ al_space_beg L + 137438953472 + 4096 <= R + 137439023104
  /\ aregion L c = al_space_beg L + c * 4294967296 /\ afreearr L c = aregion L c + 3758096384
  /\ aregion_info L c = al_space_beg L + 137438953472 + c * 128 /\ ARI_STRIDE = 128 /\ K_FREEARR_MAX = 536870912
  /\ (addr! (ASHOFF + AddrAU.seg2_lo / 8 + 1024)) < shad R /\ shad R <= shad (aregion L c)
  /\ shad (afreearr L c) = shad (aregion L c) + 469762048 /\ shlen K_FREEARR_MAX = 67108864
  /\ shad (aregion L c) + 536870912 <= shad (R + 137439023104) /\ shad (R + 137439023104) <= 0x10007fff8000
  /\ 4096 <= T /\ T + 4096 <= ATOP /\ (T + 4096 <= 0x7fff7000 \/ 0x10007fff8000 <= T)
  /\ (T + 4096 <= AddrAU.img_lo \/ AddrAU.img_hi <= T) /\ (T + 4096 <= R \/ R + 137439023104 <= T)
  /\ acache_addr L c = T + 208 + c * 80 /\ acache_addr L 0 = T + 208
  /\ 16 <= S /\ shad (aregion L c) <= shad A /\ shad A + shlen S <= shad (aregion L c) + 469762048.
Proof.
  intros L c kk ALO HC SL1 SL2. cbv zeta.
  pose proof (ao_res L ALO) as (_ & _ & RS2 & _ & _). pose proof (ao_res_hi L ALO) as RH.
  pose proof (ao_space L ALO) as SP. pose proof (ao_space_al L ALO) as SAL.
  pose proof (ao_t L ALO) as (_ & T1 & T2 & T3 & T4). pose proof (ad_t_res L ALO) as DTR.
  pose proof RunDraw.atop_range as ATR. pose proof (size_of_class_facts c HC) as (S1 & S2).
  pose proof (slot_aligned L c kk SAL HC) as AL.
  pose proof (shreg_num L c ALO HC) as (SH0 & SH2 & E1).
  unfold sclr, iclr, adisj, KLS, AIMG_LO, AIMG_HI in *.
  assert (E2 : afreearr L c = aregion L c + 3758096384) by reflexivity.
  assert (E3 : aregion_info L c = al_space_beg L + 137438953472 + c * 128) by reflexivity.
  assert (SH1 : shad (afreearr L c) = shad (aregion L c) + 469762048)
    by (rewrite E2, shad_reg by exact ALO; reflexivity).
  assert (SH3 : shad (al_res L + 137439023104) <= 0x10007fff8000).
  { rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div. unfold ASHOFF. clear - RS2 ATR. Z.div_mod_to_equations. lia. }
  assert (SH4 : (addr! (ASHOFF + AddrAU.seg2_lo / 8 + 1024)) < shad (al_res L)) by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div; unfold ASHOFF; clear - RH; Z.div_mod_to_equations; lia).
  assert (SA1 : shad (aregion L c) <= shad (aslot_addr L c kk)) by (apply shad_mono; exact SL1).
  assert (SA2 : shad (aslot_addr L c kk) + shlen (size_of_class c) <= shad (aregion L c) + 469762048).
  { rewrite <- SH1. apply shad_sep; [exact SL2|]. clear - AL. Z.div_mod_to_equations. lia. }
  assert (C0 : acache_addr L 0 = al_t L + 208) by (unfold acache_addr; lia).
  unfold K_NUM_CLASSES in HC.
  refine (conj RH (conj RS2 (conj (proj2 ATR) _))).
  repeat match goal with |- _ /\ _ => split end;
    first [assumption | reflexivity | clear - SP; lia | clear - T1 T2 T3 T4 DTR; lia | clear - S1; lia].
Qed.

Lemma dW_cases : forall L c kk sp STK A k,
  ATOP <= bv_unsigned sp - STK -> A + k <= ATOP ->
  (A + k <= aslot_addr L c kk \/ aslot_addr L c kk + size_of_class c <= A) ->
  (A + k <= shad (aslot_addr L c kk) \/ shad (aslot_addr L c kk) + shlen (size_of_class c) <= A) ->
  (A + k <= acache_addr L c \/ acache_addr L c + 80 <= A) ->
  (A + k <= acache_addr L 0 + 2576 \/ acache_addr L 0 + 2584 <= A) ->
  (A + k <= aregion_info L c \/ aregion_info L c + ARI_STRIDE <= A) ->
  (A + k <= afreearr L c \/ afreearr L c + K_FREEARR_MAX <= A) ->
  (A + k <= shad (afreearr L c) \/ shad (afreearr L c) + shlen K_FREEARR_MAX <= A) ->
  (A + k <= al_t L + 2800 \/ al_t L + 3168 <= A) ->
  disjoint_from (dW L c kk sp STK) A k.
Proof.
  intros L c kk sp STK A k SPB AT D1 D2 D4 D5 D6 D7 D8 D9. unfold dW, lcd_W. cbn [disjoint_from].
  split; [exact D1|]. split; [exact D2|]. split; [left; clear - SPB AT; lia|].
  exact (conj D4 (conj D5 (conj D6 (conj D7 (conj D8 (conj D9 I)))))).
Qed.

Lemma lcdW_slot : forall L c kk sp STK, alayout_ok L -> 1 <= c < K_NUM_CLASSES ->
  aregion L c <= aslot_addr L c kk -> aslot_addr L c kk + size_of_class c <= afreearr L c ->
  ATOP <= bv_unsigned sp - STK ->
  disjoint_from (lcd_W L c sp STK) (aslot_addr L c kk) (size_of_class c)
  /\ disjoint_from (lcd_W L c sp STK) (shad (aslot_addr L c kk)) (shlen (size_of_class c)).
Proof.
  intros L c kk sp STK ALO HC SL1 SL2 SPB. pose proof (dW_num L c kk ALO HC SL1 SL2) as N. cbv zeta in N.
  unfold K_NUM_CLASSES in HC.
  split; unfold lcd_W; cbn [disjoint_from];
    (split; [left; clear - N SL1 SL2 SPB HC; lia|]);
    repeat (split; [clear - N SL1 SL2 HC; lia|]); exact I.
Qed.

Section DWZones.
Variables (L : alayout) (c kk : Z) (sp : word) (STK : Z).
Hypothesis ALO : alayout_ok L.
Hypothesis HC : 1 <= c < K_NUM_CLASSES.
Hypothesis SL1 : aregion L c <= aslot_addr L c kk.
Hypothesis SL2 : aslot_addr L c kk + size_of_class c <= afreearr L c.
Hypothesis SPB : ATOP <= bv_unsigned sp - STK.

Lemma dW_img : forall A k, AddrAU.img_lo <= A -> 0 <= k -> A + k <= AddrAU.img_hi -> disjoint_from (dW L c kk sp STK) A k.
Proof.
  intros A k H1 H2 H3. pose proof (dW_num L c kk ALO HC SL1 SL2) as N. cbv zeta in N.
  unfold K_NUM_CLASSES in HC. apply dW_cases; [exact SPB| ..]; clear - N SL1 SL2 H1 H2 H3 HC; lia.
Qed.

Lemma dW_gsh : forall A k, (addr! (ASHOFF + AddrAU.seg2_lo / 8)) <= A -> 0 <= k -> A + k <= (addr! (ASHOFF + AddrAU.seg2_lo / 8 + 1024)) -> disjoint_from (dW L c kk sp STK) A k.
Proof.
  intros A k H1 H2 H3. pose proof (dW_num L c kk ALO HC SL1 SL2) as N. cbv zeta in N.
  unfold K_NUM_CLASSES in HC. apply dW_cases; [exact SPB| ..]; clear - N SL1 SL2 H1 H2 H3 HC; lia.
Qed.

Lemma dW_ctx : forall A k, al_ctx L <= A -> 0 <= k -> A + k <= al_ctx L + 65536 -> disjoint_from (dW L c kk sp STK) A k.
Proof.
  intros A k H1 H2 H3. pose proof (dW_num L c kk ALO HC SL1 SL2) as N. cbv zeta in N.
  pose proof (ao_ctx L ALO) as (_ & _ & C2 & C3 & _). pose proof (ad_ctx_res L ALO) as DCR.
  pose proof (ad_t_ctx L ALO) as DTC. unfold sclr, adisj, KLS in C3, DCR, DTC. unfold K_NUM_CLASSES in HC.
  apply dW_cases; [exact SPB| ..]; clear - N SL1 SL2 H1 H2 H3 C2 C3 DCR DTC HC; lia.
Qed.

Lemma dW_t : forall A k, al_t L <= A -> 0 <= k -> A + k <= al_t L + 4096 ->
  (A + k <= acache_addr L c \/ acache_addr L c + 80 <= A) ->
  (A + k <= acache_addr L 0 + 2576 \/ acache_addr L 0 + 2584 <= A) ->
  (A + k <= al_t L + 2800 \/ al_t L + 3168 <= A) ->
  disjoint_from (dW L c kk sp STK) A k.
Proof.
  intros A k H1 H2 H3 D4 D5 D9. pose proof (dW_num L c kk ALO HC SL1 SL2) as N. cbv zeta in N.
  unfold K_NUM_CLASSES in HC.
  apply dW_cases; [exact SPB| | | | exact D4| exact D5| | | | exact D9]; clear - N SL1 SL2 H1 H2 H3 HC; lia.
Qed.

Lemma dW_reg : forall c' A k, 1 <= c' < K_NUM_CLASSES -> c' <> c ->
  aregion L c' <= A -> 0 <= k -> A + k <= aregion L c' + 4294967296 -> disjoint_from (dW L c kk sp STK) A k.
Proof.
  intros c' A k HC' NE H1 H2 H3. pose proof (dW_num L c kk ALO HC SL1 SL2) as N. cbv zeta in N.
  assert (E' : aregion L c' = al_space_beg L + c' * 4294967296) by reflexivity. unfold K_NUM_CLASSES in HC, HC'.
  apply dW_cases; [exact SPB| ..]; clear - N SL1 SL2 H1 H2 H3 HC HC' NE E'; lia.
Qed.

Lemma dW_shreg : forall c' A k, 1 <= c' < K_NUM_CLASSES -> c' <> c ->
  shad (aregion L c') <= A -> 0 <= k -> A + k <= shad (aregion L c') + 536870912 -> disjoint_from (dW L c kk sp STK) A k.
Proof.
  intros c' A k HC' NE H1 H2 H3. pose proof (dW_num L c kk ALO HC SL1 SL2) as N. cbv zeta in N.
  pose proof (shreg_num L c' ALO HC') as (G1 & G2 & _). pose proof (shad_regions_sep L c' c ALO NE) as SEP.
  unfold K_NUM_CLASSES in HC.
  apply dW_cases; [exact SPB| ..]; clear - N SL1 SL2 H1 H2 H3 HC G1 G2 SEP; lia.
Qed.

Lemma dW_info : forall c', 1 <= c' < K_NUM_CLASSES -> c' <> c -> disjoint_from (dW L c kk sp STK) (aregion_info L c') 128.
Proof.
  intros c' HC' NE. pose proof (dW_num L c kk ALO HC SL1 SL2) as N. cbv zeta in N.
  assert (E' : aregion_info L c' = al_space_beg L + 137438953472 + c' * 128) by reflexivity.
  unfold K_NUM_CLASSES in HC, HC'.
  apply dW_cases; [exact SPB| ..]; clear - N SL1 SL2 HC HC' NE E'; lia.
Qed.

Lemma dW_own : forall A k, aregion L c <= A -> 0 <= k -> A + k <= afreearr L c ->
  (A + k <= aslot_addr L c kk \/ aslot_addr L c kk + size_of_class c <= A) -> disjoint_from (dW L c kk sp STK) A k.
Proof.
  intros A k H1 H2 H3 D1. pose proof (dW_num L c kk ALO HC SL1 SL2) as N. cbv zeta in N.
  unfold K_NUM_CLASSES in HC.
  apply dW_cases; [exact SPB| | exact D1| ..]; clear - N SL1 SL2 H1 H2 H3 HC; lia.
Qed.

Lemma dW_shown : forall A k, shad (aregion L c) <= A -> 0 <= k -> A + k <= shad (aregion L c) + 469762048 ->
  (A + k <= shad (aslot_addr L c kk) \/ shad (aslot_addr L c kk) + shlen (size_of_class c) <= A) ->
  disjoint_from (dW L c kk sp STK) A k.
Proof.
  intros A k H1 H2 H3 D2. pose proof (dW_num L c kk ALO HC SL1 SL2) as N. cbv zeta in N.
  unfold K_NUM_CLASSES in HC.
  apply dW_cases; [exact SPB| | | exact D2| ..]; clear - N SL1 SL2 H1 H2 H3 HC; lia.
Qed.

Lemma dW_depot : Forall (fun iv => forall a, fst iv <= a < snd iv ->
     ~ (AddrAU.d__ZN11__sanitizerL10stackStoreE <= a < AddrAU.d__ZZN11__sanitizer17StackTracePrinter9GetOrInitEvE18stacktrace_printer) /\ ~ (al_nodes L <= a < al_nodes L + 1048576)
     /\ ~ (al_store L <= a < al_store L + 8388608)) (dW L c kk sp STK).
Proof.
  pose proof (dW_num L c kk ALO HC SL1 SL2) as N. cbv zeta in N.
  pose proof (ao_nodes L ALO) as (_ & _ & ON2 & ON3 & _). pose proof (ao_store L ALO) as (_ & _ & OS2 & OS3 & _).
  pose proof (ad_nodes_res L ALO) as DNR. pose proof (ad_store_res L ALO) as DSR.
  pose proof (ad_t_nodes L ALO) as DTN. pose proof (ad_t_store L ALO) as DTS.
  unfold sclr, adisj, KLS in ON3, OS3, DNR, DSR, DTN, DTS. unfold K_NUM_CLASSES in HC.
  unfold dW, lcd_W.
  apply Forall_cons; [intros a Ha; cbn [fst snd] in Ha; clear - N DNR DSR Ha SL1 SL2 HC; lia|].
  apply Forall_cons; [intros a Ha; cbn [fst snd] in Ha; clear - N ON3 OS3 Ha HC; lia|].
  apply Forall_cons; [intros a Ha; cbn [fst snd] in Ha; clear - N ON2 OS2 SPB Ha HC; lia|].
  apply Forall_cons; [intros a Ha; cbn [fst snd] in Ha; clear - N DTN DTS HC Ha; lia|].
  apply Forall_cons; [intros a Ha; cbn [fst snd] in Ha; clear - N DTN DTS Ha HC; lia|].
  apply Forall_cons; [intros a Ha; cbn [fst snd] in Ha; clear - N DNR DSR HC Ha; lia|].
  apply Forall_cons; [intros a Ha; cbn [fst snd] in Ha; clear - N DNR DSR Ha HC; lia|].
  apply Forall_cons; [intros a Ha; cbn [fst snd] in Ha; clear - N ON3 OS3 Ha HC; lia|].
  apply Forall_cons; [intros a Ha; cbn [fst snd] in Ha; clear - N DTN DTS Ha HC; lia|].
  apply Forall_nil.
Qed.
End DWZones.

(** the busy list without the recycled entry *)
Lemma busy_of_none : forall X c k, (forall b, In b (x_busy X) -> xb_class b = c -> xb_slot b <> k) -> busy_of X c k = None.
Proof.
  intros X c k H. unfold busy_of. destruct (List.find _ _) as [b|] eqn:E; [|reflexivity].
  apply find_some in E as (I & P). apply andb_prop in P as (P1 & P2). apply Z.eqb_eq in P1, P2.
  exfalso. exact (H b I P1 P2).
Qed.

Lemma busy_of_key : forall X b c k, In b (x_busy X) -> xb_class b = c -> xb_slot b = k ->
  List.NoDup (busy_slots X c) -> busy_of X c k = Some b.
Proof. intros X b c k I <- <- ND. exact (busy_of_uniqB X b I ND). Qed.

Lemma busy_of_rest : forall X X' b rest c k, Permutation (x_busy X) (b :: rest) -> x_busy X' = rest ->
  List.NoDup (busy_slots X c) -> (xb_class b <> c \/ xb_slot b <> k) -> busy_of X' c k = busy_of X c k.
Proof.
  intros X X' b rest c k P E ND NE.
  pose proof (busy_slots_out X X' b rest c P E) as BSP.
  assert (ND' : List.NoDup (busy_slots X' c)).
  { apply (Permutation_NoDup BSP) in ND. destruct (xb_class b =? c); [inversion ND; assumption| exact ND]. }
  destruct (busy_of X c k) as [b0|] eqn:E0.
  - apply busy_of_Some_facts in E0 as (I0 & C0 & K0).
    apply (Permutation_in _ P) in I0. destruct I0 as [<- | I0].
    + exfalso. destruct NE; congruence.
    + apply busy_of_key; [rewrite E; exact I0| exact C0| exact K0| exact ND'].
  - apply busy_of_none. intros b1 I1 C1 K1. rewrite E in I1.
    assert (I1' : In b1 (x_busy X)) by (eapply Permutation_in; [apply Permutation_sym; exact P| right; exact I1]).
    pose proof (busy_of_key X b1 c k I1' C1 K1 ND) as S. congruence.
Qed.

Lemma busy_of_gone : forall X X' b rest, Permutation (x_busy X) (b :: rest) -> x_busy X' = rest ->
  List.NoDup (busy_slots X (xb_class b)) -> busy_of X' (xb_class b) (xb_slot b) = None.
Proof.
  intros X X' b rest P E ND. apply busy_of_none. intros b1 I1 C1 K1.
  pose proof (busy_slots_out X X' b rest (xb_class b) P E) as BSP. rewrite Z.eqb_refl in BSP.
  apply (Permutation_NoDup BSP) in ND. inversion ND as [| x l NI ND']; subst.
  apply NI. rewrite <- K1. unfold busy_slots. apply in_map. apply filter_In. split; [exact I1| apply Z.eqb_eq; exact C1].
Qed.

(** AREP (both holes off) across a dealloc of the busy entry [b] (quarantined or a batch slot): the class's cache
    record, region info and free array from lcd_ret, the free array's shadow tail and the stats from lcd_retB, the slot
    free (junk, all-0xfa shadow); everything else framed across dW *)
Lemma arep_dealloc : forall H L st X b rest m X' m' sp STK RNG',
  AREP (hqs_off H) L st X m -> ahole_laws H -> alayout_ok L ->
  Permutation (x_busy X) (b :: rest) -> (xb_st b = BQuar \/ xb_st b = BBatch) ->
  4 * (c_num_freed (get_cls st (xb_class b)) + max_count st (xb_class b) / 2) <= K_FREEARR_MAX ->
  a_cinit st = true ->
  lcd_ret L st (x_busy_set X rest) (xb_class b) (xb_slot b) m (AsanCtrlSt.cache_dealloc_st st (xb_class b)) X' m' ->
  lcd_retB L RNG' st (AsanCtrlSt.cache_dealloc_st st (xb_class b)) (xb_class b) m' ->
  junk_at m' (aslot_addr L (xb_class b) (xb_slot b)) (size_of_class (xb_class b)) ->
  rw_cells asegs m' (shad (aslot_addr L (xb_class b) (xb_slot b)))
    [CB (Z.to_nat (shlen (size_of_class (xb_class b)))) (slot_shadow_bytes (size_of_class (xb_class b)) None)] ->
  munch (dW L (xb_class b) (xb_slot b) sp STK) m m' -> wmono asegs m m' -> ATOP <= bv_unsigned sp - STK ->
  AREP (hqs_off H) L (AsanCtrlSt.cache_dealloc_st st (xb_class b)) X' m'.
Proof.
  intros H L st X b rest m X' m' sp STK RNG' AR HL ALO P BS NFB CI LR LRB SJ SSH MU WM SPB.
  pose proof (cds_keep st (xb_class b) CI) as KP. cbv zeta in KP.
  destruct KP as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12).
  pose proof (cds_cls st (xb_class b) CI) as CC. cbv zeta in CC. destruct CC as (C1 & C2 & _ & _).
  cbv zeta in LR, LRB. destruct LR as (XC & LCC & LRC & LFA). destruct LRB as (_ & FAZ & STS).
  pose proof AR as (WF & RT & INST & THR & CLS & _ & _ & HD & HRO & RT2 & AVL & RT3).
  pose proof WF as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY & LIVE & FRESH & UNIQ & CINIT).
  assert (INB : In b (x_busy X)) by (eapply Permutation_in; [apply Permutation_sym; exact P| left; reflexivity]).
  destruct (BUSY b INB) as (HCB & _).
  destruct (PERC (xb_class b) HCB) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12).
  assert (KB : 0 <= xb_slot b < ndist st (xb_class b)).
  { apply A12. apply in_app_iff. right. apply in_app_iff. right. unfold busy_slots. apply in_map. apply filter_In.
    split; [exact INB| apply Z.eqb_refl]. }
  pose proof (size_of_class_facts (xb_class b) HCB) as (SZ1 & SZ2).
  pose proof (slot_in_region L st (xb_class b) (xb_slot b) ltac:(clear - SZ1; lia) (proj1 A1) KB) as (SL1 & SL2 & _).
  assert (SL2' : aslot_addr L (xb_class b) (xb_slot b) + size_of_class (xb_class b) <= afreearr L (xb_class b))
    by (unfold afreearr; clear - SL2 A1 A2; lia).
  pose proof (slot_aligned L (xb_class b) (xb_slot b) SAL HCB) as ALkk.
  assert (SHkk : shad (aslot_addr L (xb_class b) (xb_slot b)) + shlen (size_of_class (xb_class b))
                 <= shad (aregion L (xb_class b) + c_allocated_user (get_cls st (xb_class b))))
    by (apply shad_sep; [exact SL2| clear - ALkk; Z.div_mod_to_equations; lia]).
  assert (EB : x_busy X' = rest) by (destruct XC as [(_ & ->)|(_ & ->)]; reflexivity).
  assert (ECL : forall c', c' <> xb_class b -> x_cls X' c' = x_cls X c').
  { intros c' NE. destruct XC as [(_ & ->)|(_ & ->)]; cbn [x_cls x_cache_set x_free_app x_busy_set];
      rewrite (proj2 (Z.eqb_neq _ _) NE); reflexivity. }
  assert (NDB : forall c', 1 <= c' < K_NUM_CLASSES -> List.NoDup (busy_slots X c')).
  { intros c' Hc'. destruct (PERC c' Hc') as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ND & _).
    apply NoDup_app_remove_l in ND. apply NoDup_app_remove_l in ND. exact ND. }
  assert (BOR : forall c' k, 1 <= c' < K_NUM_CLASSES -> (xb_class b <> c' \/ xb_slot b <> k) ->
                busy_of X' c' k = busy_of X c' k)
    by (intros c' k Hc' NE; exact (busy_of_rest X X' b rest c' k P EB (NDB c' Hc') NE)).
  assert (BG : busy_of X' (xb_class b) (xb_slot b) = None) by exact (busy_of_gone X X' b rest P EB (NDB _ HCB)).
  pose proof (dW_num L (xb_class b) (xb_slot b) ALO HCB SL1 SL2') as N. cbv zeta in N.
  pose proof (dW_img L (xb_class b) (xb_slot b) sp STK ALO HCB SL1 SL2' SPB) as Kimg.
  pose proof (dW_gsh L (xb_class b) (xb_slot b) sp STK ALO HCB SL1 SL2' SPB) as Kgsh.
  pose proof (dW_ctx L (xb_class b) (xb_slot b) sp STK ALO HCB SL1 SL2' SPB) as Kctx.
  pose proof (dW_t L (xb_class b) (xb_slot b) sp STK ALO HCB SL1 SL2' SPB) as Kt.
  pose proof (dW_reg L (xb_class b) (xb_slot b) sp STK ALO HCB SL1 SL2' SPB) as Kreg.
  pose proof (dW_shreg L (xb_class b) (xb_slot b) sp STK ALO HCB SL1 SL2' SPB) as Kshreg.
  pose proof (dW_info L (xb_class b) (xb_slot b) sp STK ALO HCB SL1 SL2' SPB) as Kinfo.
  pose proof (dW_own L (xb_class b) (xb_slot b) sp STK ALO HCB SL1 SL2' SPB) as Kown.
  pose proof (dW_shown L (xb_class b) (xb_slot b) sp STK ALO HCB SL1 SL2' SPB) as Kshown.
  assert (KtC : forall A k, al_t L <= A -> 0 <= k -> A + k <= al_t L + 208 + 80 -> disjoint_from (dW L (xb_class b) (xb_slot b) sp STK) A k).
  { intros A k H1 H2 H3. unfold K_NUM_CLASSES in HCB.
    apply Kt; [exact H1| exact H2| clear - N H3; lia| clear - N H3 HCB; lia| clear - N H3; lia| clear - N H3; lia]. }
  split; [exact (awf_after_dealloc L st X X' b rest WF CI P BS NFB XC)|].
  split.
  { eapply arep_rt_frame; [exact MU | exact WM | exact RT |]. unfold rt_hulls, ATP88, ATSD.
    (* r2 (as          's ARepExt): ARep's cells are named (GOT_PGSZ / GOT_CFLAGS, the TLS cell ATP + 16), unfolded for lia *)
    repeat (apply Forall_cons; [cbn [fst snd]; first [apply Kimg; clear; unfold AIMG_HI, ATP, GOT_PGSZ, GOT_CFLAGS; lia | apply Kctx; clear; lia] |]). apply Forall_nil. }
  split.
  { eapply ainstance_frame; [exact MU | exact WM | exact INST | exact K3 | exact K4 | | |]; apply Kimg; clear; unfold AINSTANCE; lia. }
  split.
  { destruct THR as (T0 & T40 & CACHES & TJ & _ & UNW & TFS & TSH). unfold athread.
    split; [eapply cells_frame; [exact T0 | exact MU | exact WM | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply KtC; clear; lia]|].
    split; [eapply cells_frame; [exact T40 | exact MU | exact WM | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply KtC; clear; lia]|].
    split.
    { intros c' Hc'. destruct (Z.eq_dec c' (xb_class b)) as [-> | NE]; [exact LCC|].
      eapply acache_cells_frame; [exact MU | exact WM | exact (CACHES c' Hc') | rewrite (K10 c' NE); reflexivity
                                 | rewrite K5, CI; reflexivity | rewrite (ECL c' NE); reflexivity |].
      unfold K_NUM_CLASSES in HCB, Hc'.
      apply Kt; unfold acache_addr; clear - NE HCB Hc'; lia. }
    split; [exact (FsKit.dc_at_any2 m m' (al_t L + 2768) 32 TJ WM ltac:(clear - N; lia))|].
    split; [exact STS|].
    split; [eapply cells_frame; [exact UNW | exact MU | exact WM | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply Kt; clear - N HCB; unfold K_NUM_CLASSES in HCB; lia]|].
    split; [destruct TFS as (fs & TF1 & TF2); exists fs; split; [eapply cells_frame; [exact TF1 | exact MU | exact WM | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply KtC; clear; lia] | exact TF2]|].
    eapply wr_at_transport; [exact TSH | exact WM]. }
  split.
  { intros c' Hc'. destruct (CLS c' Hc') as (REG & FARR & SLOTS & SHADOW).
    destruct (PERC c' Hc') as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & QLENF & QLENC & QCNTB & QND & QRANGE).
    pose proof (size_of_class_facts c' Hc') as [QS QS16].
    pose proof (aregion_mod L c' SAL) as RM'.
    assert (AM8 : (aregion L c' + c_allocated_user (get_cls st c')) mod 8 = 0).
    { pose proof (mod16_of_class _ _ Q3 QS16 ltac:(clear - QS; lia)) as AM. clear - AM RM'. Z.div_mod_to_equations. lia. }
    destruct (Z.eq_dec c' (xb_class b)) as [E | NE].
    - subst c'. split; [exact LRC|]. split; [exact LFA|]. split.
      + eapply (aslots_update L _ m m' MU WM st _ X X' (xb_class b) (xb_slot b));
          [exact SLOTS | unfold ndist; rewrite K12; reflexivity | exact K12 | exact K11 | | | intros _; rewrite BG; exact SJ].
        * intros k Hk NEk. split; [apply BOR; [exact HCB| right; intros E; apply NEk; symmetry; exact E]|].
          pose proof (slot_in_region L st (xb_class b) k ltac:(clear - QS; lia) (proj1 Q1) Hk) as (P5 & P4 & _). split.
          -- apply Kown; [exact P5 | clear - QS; lia | unfold afreearr; clear - P4 Q1 Q2; lia |].
             destruct (slots_disjoint L (xb_class b) k (xb_slot b) ltac:(clear - Hk; lia) ltac:(clear - KB; lia) NEk
                                      ltac:(clear - QS; lia)) as [D|D]; [left; exact D| right; exact D].
          -- intros b0 Hb0. destruct (busy_of_Some_facts X _ _ b0 Hb0) as (I0 & C0 & K0).
             exact (conj C0 (conj K0 (awf_fits L st X b0 WF I0))).
        * intros POS. apply Kown; [clear - Q1; lia | clear - POS; lia | unfold afreearr; clear - Q1 Q2; lia | right; clear - SL2; lia].
      + eapply (aslot_shadow_update L _ m m' MU WM st _ X X' (xb_class b) (xb_slot b));
          [exact SHADOW | unfold ndist; rewrite K12; reflexivity | exact K12 | exact K11 | | | intros _; rewrite BG; exact SSH
          | apply shlen_nonneg; clear - QS; lia].
        * intros k Hk NEk. split; [apply BOR; [exact HCB| right; intros E; apply NEk; symmetry; exact E]|].
          pose proof (slot_in_region L st (xb_class b) k ltac:(clear - QS; lia) (proj1 Q1) Hk) as (P5 & P4 & P0).
          pose proof (slot_aligned L (xb_class b) k SAL HCB) as ALk.
          pose proof (shad_reg_le L (xb_class b) (k * size_of_class (xb_class b)) (size_of_class (xb_class b)) ALO
                        ltac:(pose proof (aregion_mod L (xb_class b) SAL) as RMb; unfold aslot_addr in ALk;
                              clear - ALk RMb; Z.div_mod_to_equations; lia)
                        P0 ltac:(clear - QS; lia) ltac:(unfold aslot_addr in P4; clear - P4 Q1 Q2; unfold K_FREEARR_OFF in Q2; lia))
            as (S1 & S2).
          change (aregion L (xb_class b) + k * size_of_class (xb_class b)) with (aslot_addr L (xb_class b) k) in S1, S2.
          apply Kshown; [exact S1 | apply shlen_nonneg; clear - QS; lia | exact S2 |].
          destruct (slot_shad_disj L (xb_class b) k (xb_slot b) ALO HCB ltac:(clear - Hk; lia) ltac:(clear - KB; lia) NEk)
            as [D|D]; [left; exact D| right; exact D].
        * intros POS.
          pose proof (shad_reg_le L (xb_class b) (c_allocated_user (get_cls st (xb_class b)))
                        (c_mapped_user (get_cls st (xb_class b)) - c_allocated_user (get_cls st (xb_class b))) ALO
                        ltac:(pose proof (aregion_mod L (xb_class b) SAL) as RMb; clear - AM8 RMb; Z.div_mod_to_equations; lia)
                        ltac:(clear - Q1; lia) ltac:(clear - Q1; lia) ltac:(clear - Q2; unfold K_FREEARR_OFF in Q2; lia))
            as (S1 & S2).
          apply Kshown; [exact S1 | clear - POS; lia | exact S2 | right; exact SHkk].
    - split; [| split; [| split]].
      + eapply aregion_cells_frame; [exact MU | exact WM | exact REG | rewrite (K10 c' NE); reflexivity
                                    | rewrite (K10 c' NE); reflexivity | rewrite (K10 c' NE); reflexivity
                                    | rewrite (K10 c' NE); reflexivity | exact (Kinfo c' Hc' NE)].
      + eapply afreearray_frame; [exact MU | exact WM | exact FARR | rewrite (K10 c' NE); reflexivity
                                 | rewrite (K10 c' NE); reflexivity | rewrite (ECL c' NE); reflexivity | exact QLENF | exact Q5
                                 | | clear - Q6; lia |].
        * apply (Kreg c'); [exact Hc'| exact NE| unfold afreearr, K_FREEARR_OFF; clear; lia| clear - Q5 Q6; lia
                           | unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX in *; clear - Q6; lia].
        * pose proof (shad_in_region L c' (afreearr L c') (c_mapped_free_array (get_cls st c')) ALO
                        ltac:(unfold afreearr, K_FREEARR_OFF; clear; lia) ltac:(unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX in *; clear - Q6; lia)
                        ltac:(unfold afreearr, K_FREEARR_OFF; clear - RM'; Z.div_mod_to_equations; lia)) as (S1 & S2).
          apply (Kshreg c'); [exact Hc'| exact NE| exact S1| apply shlen_nonneg; clear - Q5 Q6; lia| exact S2].
      + eapply (aslots_update L _ m m' MU WM st _ X X' c' (-1));
          [exact SLOTS | unfold ndist; rewrite (K10 c' NE); reflexivity | rewrite (K10 c' NE); reflexivity
          | rewrite (K10 c' NE); reflexivity | | | intros Hk; exfalso; clear - Hk; lia].
        * intros k Hk _. pose proof (slot_in_region L st c' k ltac:(clear - QS; lia) (proj1 Q1) Hk) as (P5 & P4 & P0).
          split; [apply BOR; [exact Hc'| left; intros E; apply NE; symmetry; exact E]|]. split.
          -- apply (Kreg c'); [exact Hc'| exact NE| exact P5| clear - QS; lia| clear - P4 Q1 Q2; unfold K_FREEARR_OFF in *; lia].
          -- intros b0 Hb0. destruct (busy_of_Some_facts X _ _ b0 Hb0) as (I0 & C0 & K0).
             exact (conj C0 (conj K0 (awf_fits L st X b0 WF I0))).
        * intros POS. apply (Kreg c'); [exact Hc'| exact NE| clear - Q1; lia| clear - POS; lia
                                       | clear - Q1 Q2; unfold K_FREEARR_OFF in *; lia].
      + eapply (aslot_shadow_update L _ m m' MU WM st _ X X' c' (-1));
          [exact SHADOW | unfold ndist; rewrite (K10 c' NE); reflexivity | rewrite (K10 c' NE); reflexivity
          | rewrite (K10 c' NE); reflexivity | | | intros Hk; exfalso; clear - Hk; lia | apply shlen_nonneg; clear - QS; lia].
        * intros k Hk _. split; [apply BOR; [exact Hc'| left; intros E; apply NE; symmetry; exact E]|].
          pose proof (slot_in_region L st c' k ltac:(clear - QS; lia) (proj1 Q1) Hk) as (P5 & P4 & P0).
          pose proof (slot_aligned L c' k SAL Hc') as ALk.
          pose proof (shad_in_region L c' (aslot_addr L c' k) (size_of_class c') ALO P5
                        ltac:(clear - P4 Q1 Q2; unfold K_FREEARR_OFF in *; lia)
                        ltac:(clear - ALk; Z.div_mod_to_equations; lia)) as (S1 & S2).
          apply (Kshreg c'); [exact Hc'| exact NE| exact S1| apply shlen_nonneg; clear - QS; lia| exact S2].
        * intros POS.
          pose proof (shad_in_region L c' (aregion L c' + c_allocated_user (get_cls st c'))
                        (c_mapped_user (get_cls st c') - c_allocated_user (get_cls st c')) ALO
                        ltac:(clear - Q1; lia) ltac:(clear - Q1 Q2; unfold K_FREEARR_OFF in *; lia) AM8) as (S1 & S2).
          apply (Kshreg c'); [exact Hc'| exact NE| exact S1| clear - POS; lia| exact S2]. }
  split; [exact I|]. split; [exact I|].
  split; [exact (hd_frame H HL L m m' _ HD MU WM (dW_depot L (xb_class b) (xb_slot b) sp STK ALO HCB SL1 SL2' SPB))|].
  split; [eapply arelro_frame; [exact MU | exact HRO | apply Kimg; clear; unfold ARELRO_LO, ARELRO_HI; lia]|].
  split; [eapply arep_rt2_frame; [exact MU | exact WM | exact RT2 | | |]; apply Kimg; clear; lia|].
  split; [| eapply arep_rt3_frame; [exact MU | exact WM | exact RT3 |]; unfold rt3_hulls;
            (* r2 (as ARepExt): GOT_PGSZ is named; the RELRO shadow block is ARep's closed expression (shiftr + KLOW), its
               two bounds decided by computation *)
            repeat (apply Forall_cons; [cbn [fst snd]; first [apply Kimg; clear; unfold AIMG_HI, GOT_PGSZ; lia
                                                             | apply Kgsh; [apply Z.leb_le; vm_compute; reflexivity| lia
                                                                           | apply Z.leb_le; vm_compute; reflexivity] ] |]);
            apply Forall_nil].
  intros c' Hc'. destruct (PERC c' Hc') as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & _).
  pose proof (aregion_mod L c' SAL) as RM'.
  assert (MM8 : c_mapped_user (get_cls st c') mod 8 = 0) by (clear - Q4; unfold K_USER_MAP in Q4; Z.div_mod_to_equations; lia).
  destruct (Z.eq_dec c' (xb_class b)) as [E | NE].
  - subst c'. destruct (AVL (xb_class b) HCB) as (Z1 & _). unfold ashadow_avail. cbv zeta. rewrite K11.
    split; [| exact FAZ].
    eapply azero_frame; [exact Z1 | exact MU | exact WM |]. intros POS.
    pose proof (shad_reg_le L (xb_class b) (c_mapped_user (get_cls st (xb_class b)))
                  (K_FREEARR_OFF - c_mapped_user (get_cls st (xb_class b))) ALO MM8
                  ltac:(clear - Q1; lia) ltac:(clear - Q2; lia) ltac:(unfold K_FREEARR_OFF; clear; lia)) as (S1 & S2).
    assert (SHU : shad (aregion L (xb_class b) + c_allocated_user (get_cls st (xb_class b)))
                  <= shad (aregion L (xb_class b) + c_mapped_user (get_cls st (xb_class b))))
      by (apply shad_mono; clear - Q1; lia).
    apply Kshown; [exact S1 | clear - POS; lia | exact S2 | right; clear - SHkk SHU; lia].
  - eapply (ashadow_avail_frame L _ m m' MU WM st); [exact (AVL c' Hc') | rewrite (K10 c' NE); reflexivity
                                                  | rewrite (K10 c' NE); reflexivity | |].
    + intros POS.
      pose proof (shad_in_region L c' (aregion L c' + c_mapped_user (get_cls st c')) (K_FREEARR_OFF - c_mapped_user (get_cls st c'))
                    ALO ltac:(clear - Q1; lia) ltac:(unfold K_FREEARR_OFF; clear - Q2; lia)
                    ltac:(clear - MM8 RM'; Z.div_mod_to_equations; lia)) as (S1 & S2).
      apply (Kshreg c'); [exact Hc'| exact NE| exact S1| clear - POS; lia| exact S2].
    + intros POS.
      pose proof (shad_in_region L c' (afreearr L c' + c_mapped_free_array (get_cls st c'))
                    (K_FREEARR_MAX - c_mapped_free_array (get_cls st c')) ALO
                    ltac:(unfold afreearr, K_FREEARR_OFF; clear - Q5 Q6; lia) ltac:(unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX; clear; lia)
                    ltac:(unfold afreearr, K_FREEARR_OFF; unfold K_FREEARR_MAP in Q7; clear - Q7 RM'; Z.div_mod_to_equations; lia))
        as (S1 & S2).
      apply (Kshreg c'); [exact Hc'| exact NE| exact S1| clear - POS; lia| exact S2].
Qed.

(** ** the rest of DREC after a dealloc *)
Lemma cds_mfa_mono : forall st c, a_cinit st = true ->
  c_mapped_free_array (get_cls st c) <= c_mapped_free_array (get_cls (AsanCtrlSt.cache_dealloc_st st c) c).
Proof.
  intros st c CI. pose proof (cds_cls st c CI) as CC. cbv zeta in CC. destruct CC as (_ & _ & C3 & C4).
  destruct (Z.eq_dec (c_count (get_cls st c)) (max_count st c)) as [E|E].
  - destruct (C4 E) as (_ & _ & D3). rewrite D3.
    destruct ((c_num_freed (get_cls st c) + max_count st c / 2) * 4 <=? c_mapped_free_array (get_cls st c)) eqn:EB.
    + lia.
    + apply Z.leb_gt in EB.
      pose proof (rup_ge ((c_num_freed (get_cls st c) + max_count st c / 2) * 4) K_FREEARR_MAP
                    ltac:(unfold K_FREEARR_MAP; lia)) as (RG & _).
      lia.
  - destruct (C3 E) as (_ & D2 & _). rewrite D2. lia.
Qed.

(** arng at the new state: the class's free array grew by lcd_retB's ranges *)
Lemma arng_dealloc : forall L RNG RNG' st m', alayout_ok L -> arng L RNG st -> ITreeAU2.fp_le RNG RNG' ->
  a_cinit st = true -> forall c, 1 <= c < K_NUM_CLASSES ->
  0 <= c_mapped_free_array (get_cls st c) -> c_mapped_free_array (get_cls st c) mod 8 = 0 ->
  lcd_retB L RNG' st (AsanCtrlSt.cache_dealloc_st st c) c m' ->
  arng L RNG' (AsanCtrlSt.cache_dealloc_st st c).
Proof.
  intros L RNG RNG' st m' ALO AN LE CI c HC M0 M8 LRB.
  pose proof (cds_keep st c CI) as KP. cbv zeta in KP.
  destruct KP as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12).
  pose proof (cds_mfa_mono st c CI) as MONO.
  cbv zeta in LRB. destruct LRB as (BW & _ & _).
  pose proof (arng_mono L RNG RNG' st LE AN) as AN'.
  destruct AN' as (A1 & A2 & A3 & A4 & A5 & A6 & A6a & A6b & A6c & A7 & A8 & A9 & A10).
  assert (SC : sec_chunks_of (AsanCtrlSt.cache_dealloc_st st c) = sec_chunks_of st)
    by (unfold sec_chunks_of, achunks; rewrite K6, K8, K9; reflexivity).
  assert (FM : afreearr L c mod 8 = 0).
  { unfold afreearr, K_FREEARR_OFF. pose proof (aregion_mod L c (ao_space_al L ALO)) as RM. clear - RM.
    Z.div_mod_to_equations. lia. }
  refine (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj A6a (conj A6b (conj A6c
            (conj _ (conj _ (conj _ A10)))))))))))).
  - intros c' Hc'. cbv zeta. destruct (Z.eq_dec c' c) as [-> | NE].
    + destruct (A7 c HC) as (B1 & B2 & B3 & B4). rewrite K11. split; [exact B1|]. split; [exact B2|].
      destruct BW as [EQ | (RA & RSH & BW)]; [rewrite EQ; exact (conj B3 B4)|].
      set (mfa := c_mapped_free_array (get_cls st c)) in *.
      set (mfa' := c_mapped_free_array (get_cls (AsanCtrlSt.cache_dealloc_st st c) c)) in *.
      split.
      * replace mfa' with (mfa + (mfa' - mfa)) by lia.
        apply rng_merge; [exact BW| lia| lia| exact B3| exact RA].
      * replace (shlen mfa') with (shlen mfa + shlen (mfa' - mfa))
          by (rewrite !shlen_div; clear - M0 M8 MONO; Z.div_mod_to_equations; lia).
        apply rng_merge; [exact BW| apply shlen_nonneg; lia| apply shlen_nonneg; lia| exact B4|].
        rewrite <- shad_add_shlen by exact FM. exact RSH.
    + rewrite (K10 c' NE). exact (A7 c' Hc').
  - rewrite K3. exact A8.
  - rewrite SC. exact A9.
Qed.

Lemma xrec_one : forall X X' b rest, Permutation (x_busy X) (b :: rest) -> x_busy X' = rest ->
  List.NoDup (busy_slots X (xb_class b)) -> xrec X [(xb_class b, xb_slot b)] X'.
Proof.
  intros X X' b rest P E ND b'. split.
  - intros I. split; [eapply Permutation_in; [apply Permutation_sym; exact P| right; rewrite <- E; exact I]|].
    intros [EK | []]. injection EK as E1 E2.
    pose proof (busy_slots_out X X' b rest (xb_class b) P E) as BSP. rewrite Z.eqb_refl in BSP.
    apply (Permutation_NoDup BSP) in ND. inversion ND as [| x l NI ND']; subst.
    apply NI. rewrite E2. unfold busy_slots. apply in_map. apply filter_In.
    split; [exact I| rewrite E1; apply Z.eqb_refl].
  - intros (I & NK). apply (Permutation_in _ P) in I. rewrite E. destruct I as [<- | I]; [| exact I].
    exfalso. apply NK. left. reflexivity.
Qed.

(** every range of dW is one ASec knows (sec_untouched) *)
Lemma dW_known : forall L c kk sp STK, alayout_ok L -> 1 <= c < K_NUM_CLASSES ->
  aregion L c <= aslot_addr L c kk -> aslot_addr L c kk + size_of_class c <= afreearr L c ->
  ATOP <= bv_unsigned sp - STK -> sec_untouched L (dW L c kk sp STK).
Proof.
  intros L c kk sp STK ALO HC SL1 SL2 SPB. pose proof (dW_num L c kk ALO HC SL1 SL2) as N. cbv zeta in N.
  assert (SB : shad (aregion L c) = shad (al_space_beg L) + c * 536870912).
  { unfold aregion, K_REGION. pose proof (ao_space_al L ALO) as SAL.
    rewrite shad_add by (clear - SAL; Z.div_mod_to_equations; lia). change (2^32) with 4294967296. clear.
    Z.div_mod_to_equations. lia. }
  unfold K_NUM_CLASSES in HC. unfold sec_untouched, aknown, dW, lcd_W.
  apply Forall_cons; [intros a Ha; cbn [fst snd] in Ha; do 7 right; left; clear - N SL1 SL2 HC Ha; lia|].
  apply Forall_cons; [intros a Ha; cbn [fst snd] in Ha; do 1 right; left; clear - N SB HC Ha; lia|].
  apply Forall_cons; [intros a Ha; cbn [fst snd] in Ha; do 4 right; left; clear - SPB Ha; lia|].
  apply Forall_cons; [intros a Ha; cbn [fst snd] in Ha; do 5 right; left; clear - N HC Ha; lia|].
  apply Forall_cons; [intros a Ha; cbn [fst snd] in Ha; do 5 right; left; clear - N Ha; lia|].
  apply Forall_cons; [intros a Ha; cbn [fst snd] in Ha; do 7 right; left; clear - N HC Ha; lia|].
  apply Forall_cons; [intros a Ha; cbn [fst snd] in Ha; do 7 right; left; clear - N HC Ha; lia|].
  apply Forall_cons; [intros a Ha; cbn [fst snd] in Ha; do 1 right; left; clear - N SB HC Ha; lia|].
  apply Forall_cons; [intros a Ha; cbn [fst snd] in Ha; do 5 right; left; clear - N Ha; lia|].
  apply Forall_nil.
Qed.

Lemma sec_chunks_of_qplusB : forall st bs,
  sec_chunks_of (qplus st bs) = sec_chunks_of st ++ List.filter is_sec (flat_map b_chunks bs).
Proof.
  intros st bs. unfold sec_chunks_of, achunks, qplus, set_qglob. cbn [a_live a_qloc a_qglob].
  rewrite !flat_map_app, !List.filter_app, <- !app_assoc. reflexivity.
Qed.

(** DREC's ASec over its longer chunk list, across a write ASec knows, at a state with the same chunks *)
Lemma asecc_dealloc : forall L st st' X X' ex m m' W,
  ASECc (sec_chunks_of st ++ List.filter is_sec ex) L st X m -> munch W m m' -> wmono asegs m m' -> sec_untouched L W ->
  a_nsec st' = a_nsec st -> a_nres st' = a_nres st -> a_ptr_array st' = a_ptr_array st ->
  a_live st' = a_live st -> a_qloc st' = a_qloc st -> a_qglob st' = a_qglob st ->
  ASECc (sec_chunks_of st' ++ List.filter is_sec ex) L st' X' m'.
Proof.
  intros L st st' X X' ex m m' W AS MU WM SU E1 E2 E3 E4 E5 E6.
  assert (SC : forall B, sec_chunks_of (qplus st' B) = sec_chunks_of (qplus st B)).
  { intros B. unfold sec_chunks_of, achunks, qplus, set_qglob. cbn [a_live a_qloc a_qglob]. rewrite E4, E5, E6.
    reflexivity. }
  pose proof (asec_hs_frame L (qplus st [mkABatch 0 0 ex]) (qplus st' [mkABatch 0 0 ex]) X X' m m' W) as F.
  unfold ASEC_of in F. rewrite !sec_chunks_of_qplusB in F. cbn [flat_map b_chunks] in F. rewrite !app_nil_r in F.
  apply F; [exact AS| exact MU| exact WM| exact SU|].
  unfold sec_same. rewrite SC. unfold qplus, set_qglob. cbn [a_nsec a_nres a_ptr_array a_live]. rewrite E1, E2, E3, E4.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [intros; reflexivity| apply Permutation_refl].
Qed.

Lemma sub_fp_dW : forall L c kk sp STK, sub_fp (lcd_W L c sp STK) (dW L c kk sp STK).
Proof. intros L c kk sp STK x Hx. unfold dW in Hx. cbn [outside] in Hx. exact (proj2 (proj2 Hx)). Qed.

(** a batch slot's shadow is a free slot's *)
Lemma batch_shadow_none : forall S b, xb_st b = BBatch ->
  length (slot_shadow_bytes S (Some b)) = Z.to_nat (shlen S) -> slot_shadow_bytes S (Some b) = slot_shadow_bytes S None.
Proof.
  intros S b BB LEN. unfold slot_shadow_bytes in *. cbv zeta in *. rewrite BB in *. cbv iota beta in *.
  rewrite <- !repeat_app in *. rewrite repeat_length in LEN. rewrite LEN. reflexivity.
Qed.

(** DREC after a dealloc *)
Lemma drec_dealloc : forall H RNG RNG' L st X ex m b rest X' m' sp STK,
  DREC H RNG L st X ex m -> ahole_laws H -> Permutation (x_busy X) (b :: rest) ->
  (xb_st b = BQuar \/ xb_st b = BBatch) -> ITreeAU2.fp_le RNG RNG' ->
  lcd_ret L st (x_busy_set X rest) (xb_class b) (xb_slot b) m (AsanCtrlSt.cache_dealloc_st st (xb_class b)) X' m' ->
  lcd_retB L RNG' st (AsanCtrlSt.cache_dealloc_st st (xb_class b)) (xb_class b) m' ->
  junk_at m' (aslot_addr L (xb_class b) (xb_slot b)) (size_of_class (xb_class b)) ->
  rw_cells asegs m' (shad (aslot_addr L (xb_class b) (xb_slot b)))
    [CB (Z.to_nat (shlen (size_of_class (xb_class b)))) (slot_shadow_bytes (size_of_class (xb_class b)) None)] ->
  munch (dW L (xb_class b) (xb_slot b) sp STK) m m' -> wmono asegs m m' -> ATOP <= bv_unsigned sp - STK ->
  DREC H RNG' L (AsanCtrlSt.cache_dealloc_st st (xb_class b)) X' ex m'.
Proof.
  intros H RNG RNG' L st X ex m b rest X' m' sp STK DR HL P BS LE LR LRB SJ SSH MU WM SPB.
  pose proof DR as (AR & AS & AN & RS & CI).
  pose proof AS as ((ALO & _) & _).
  pose proof AR as (WF & _).
  pose proof WF as (_ & _ & SAL & _ & _ & PERC & _ & BUSY & _).
  assert (INB : In b (x_busy X)) by (eapply Permutation_in; [apply Permutation_sym; exact P| left; reflexivity]).
  destruct (BUSY b INB) as (HCB & _).
  destruct (lcd_pre_of_drec H RNG L st X ex m (xb_class b) DR HCB) as (sj & LP).
  unfold lcd_pre in LP. cbv zeta in LP.
  destruct LP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & NFB & _).
  destruct (PERC (xb_class b) HCB) as (Q1 & Q2 & _ & _ & Q5 & Q6 & Q7 & _ & _ & _ & _ & QRANGE).
  assert (KB : 0 <= xb_slot b < ndist st (xb_class b)).
  { apply QRANGE. apply in_app_iff. right. apply in_app_iff. right. unfold busy_slots. apply in_map. apply filter_In.
    split; [exact INB| apply Z.eqb_refl]. }
  pose proof (size_of_class_facts (xb_class b) HCB) as (SZ1 & SZ2).
  pose proof (slot_in_region L st (xb_class b) (xb_slot b) ltac:(clear - SZ1; lia) (proj1 Q1) KB) as (SL1 & SL2 & _).
  assert (SL2' : aslot_addr L (xb_class b) (xb_slot b) + size_of_class (xb_class b) <= afreearr L (xb_class b))
    by (unfold afreearr; clear - SL2 Q1 Q2; lia).
  pose proof (cds_keep st (xb_class b) CI) as KP. cbv zeta in KP.
  destruct KP as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12).
  refine (conj (arep_dealloc H L st X b rest m X' m' sp STK RNG' AR HL ALO P BS NFB CI LR LRB SJ SSH MU WM SPB)
            (conj _ (conj _ (conj (RSEC_mono _ RNG RNG' LE RS) K5)))).
  - exact (asecc_dealloc L st _ X X' ex m m' _ AS MU WM (dW_known L (xb_class b) (xb_slot b) sp STK ALO HCB SL1 SL2' SPB)
                         K4 K3 K2 K6 K8 K9).
  - apply (arng_dealloc L RNG RNG' st m' ALO AN LE CI (xb_class b) HCB);
      [clear - Q5 Q6; lia| unfold K_FREEARR_MAP in Q7; clear - Q7; Z.div_mod_to_equations; lia| exact LRB].
Qed.

(** ** (b): QuarantineCallback::Recycle on a primary entry, from W5p *)
Theorem prim_step : qcrp_stmtA -> prim_stepA.
Proof.
  intros W5 RNG R k Q ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m H L st X ex c n kk CBO lo SPC RCB ST ATL LO MI TP A0 A1 CB DR HL QE RSTK K.
  destruct QE as (b1 & ctx & INB0). cbn [fst snd] in INB0.
  assert (EXB : exists b, In b (x_busy X) /\ xb_class b = c /\ xb_slot b = kk /\ xb_n b = n /\ xb_st b = BQuar)
    by (exists (mkXBusy c kk n BQuar b1 ctx); exact (conj INB0 (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))))).
  clear INB0. destruct EXB as (b & INB & BC & BK & BN & BS). subst c kk n.
  pose proof DR as (AR & AS & AN & RS & CI).
  pose proof AR as (WF & _ & INST & _ & CLS & _).
  pose proof WF as (_ & _ & SAL & _ & _ & PERC & _ & BUSY & _).
  destruct (BUSY b INB) as (HCB & BM). rewrite BS in BM. destruct BM as (NB1 & _).
  destruct (lcd_pre_of_drec H RNG L st X ex m (xb_class b) DR HCB) as (sj & LP).
  destruct (in_split _ _ INB) as (l1 & l2 & EL).
  assert (P : Permutation (x_busy X) (b :: l1 ++ l2)) by (rewrite EL; apply Permutation_sym, Permutation_middle).
  destruct (PERC (xb_class b) HCB) as (Q1 & Q2 & _ & _ & _ & _ & _ & _ & _ & _ & QND & QRANGE).
  assert (KB : 0 <= xb_slot b < ndist st (xb_class b)).
  { apply QRANGE. apply in_app_iff. right. apply in_app_iff. right. unfold busy_slots. apply in_map. apply filter_In.
    split; [exact INB| apply Z.eqb_refl]. }
  assert (NDc : List.NoDup (busy_slots X (xb_class b))).
  { apply NoDup_app_remove_l in QND. apply NoDup_app_remove_l in QND. exact QND. }
  pose proof (busy_of_uniqB X b INB NDc) as BO.
  destruct (CLS (xb_class b) HCB) as (_ & _ & (SLOTS & _) & (SHADOW & _)).
  pose proof (SLOTS (xb_slot b) KB) as SB. rewrite BO in SB.
  pose proof (SHADOW (xb_slot b) KB) as SH. rewrite BO in SH.
  pose proof (size_of_class_facts (xb_class b) HCB) as (SZ1 & SZ2).
  pose proof (slot_in_region L st (xb_class b) (xb_slot b) ltac:(clear - SZ1; lia) (proj1 Q1) KB) as (SL1 & SL2 & SL0).
  pose proof (slot_aligned L (xb_class b) (xb_slot b) SAL HCB) as ALkk.
  pose proof AN as (_ & _ & _ & _ & _ & _ & _ & _ & _ & N7 & _).
  destruct (N7 (xb_class b) HCB) as (R1 & R2 & _ & _).
  eapply W5 with (b := b) (rest := l1 ++ l2) (sj := sj) (CBO := CBO) (lo := lo) (L := L) (st := st) (X := X) (m := m).
  - exact SPC.
  - exact RCB.
  - unfold aslot_addr in SL2. clear - SL2 Q1. nia.
  - exact (proj1 Q2).
  - unfold AREQMAX in NB1. clear - NB1. lia.
  - exact ST.
  - exact ATL.
  - exact LO.
  - exact MI.
  - exact TP.
  - exact A0.
  - exact A1.
  - exact CB.
  - exact BS.
  - exact P.
  - exact KB.
  - exact SB.
  - exact SH.
  - exact INST.
  - exact LP.
  - exact RSTK.
  - eapply rng_sub; [exact R1| exact SL1| clear - SL2 Q1; lia].
  - eapply rng_sub; [exact R2| apply shad_mono; exact SL1|].
    pose proof (shad_sep _ _ _ SL2 ltac:(clear - ALkk; Z.div_mod_to_equations; lia)) as S1.
    pose proof (shad_mono (aregion L (xb_class b) + c_allocated_user (get_cls st (xb_class b)))
                          (aregion L (xb_class b) + c_mapped_user (get_cls st (xb_class b))) ltac:(clear - Q1; lia)) as S2.
    rewrite (shad_add_shlen (aregion L (xb_class b)) (c_mapped_user (get_cls st (xb_class b))))
      in S2 by (pose proof (aregion_mod L (xb_class b) SAL) as RM; clear - RM; Z.div_mod_to_equations; lia).
    clear - S1 S2. lia.
  - intros st' X' RNG' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' LE EST LR LRB SJ SSH MU WM MI' ST' M3.
    pose proof LR as LR0. cbv zeta in LR0. destruct LR0 as (XC & _).
    assert (EB : x_busy X' = l1 ++ l2) by (destruct XC as [(_ & ->)|(_ & ->)]; reflexivity).
    eapply K; [exact LE| exact EST| exact (xrec_one X X' b (l1 ++ l2) P EB NDc)| | exact MU| exact WM| exact MI'| exact ST'].
    subst st'.
    exact (drec_dealloc H RNG RNG' L st X ex m b (l1 ++ l2) X' m' sp QCR_STK DR HL P (or_introl BS) LE LR LRB SJ SSH MU WM
             ltac:(clear - ATL LO; lia)).
Qed.

(** ** (b): LocalCache::Deallocate on a batch slot, from W6 *)
Theorem batch_step : lcd_stmtA -> batch_stepA.
Proof.
  intros W6 RNG R k Q ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m H L st X ex q lo ST ATL LO MI TP A0 A1 A2 A3 DR HL EXB RSTK K.
  destruct EXB as (b & INB & BS & BC & BK). subst q.
  rewrite <- BC in A2, K |- *.
  pose proof DR as (AR & AS & AN & RS & CI).
  pose proof AS as ((ALO & _) & _).
  pose proof AR as (WF & _ & _ & _ & CLS & _).
  pose proof WF as (_ & _ & SAL & _ & _ & PERC & _ & BUSY & _).
  destruct (BUSY b INB) as (HCB & _).
  destruct (lcd_pre_of_drec H RNG L st X ex m (xb_class b) DR HCB) as (sj & LP).
  destruct (in_split _ _ INB) as (l1 & l2 & EL).
  assert (P : Permutation (x_busy X) (b :: l1 ++ l2)) by (rewrite EL; apply Permutation_sym, Permutation_middle).
  destruct (PERC (xb_class b) HCB) as (Q1 & Q2 & _ & _ & _ & _ & _ & _ & _ & _ & QND & QRANGE).
  assert (KB : 0 <= xb_slot b < ndist st (xb_class b)).
  { apply QRANGE. apply in_app_iff. right. apply in_app_iff. right. unfold busy_slots. apply in_map. apply filter_In.
    split; [exact INB| apply Z.eqb_refl]. }
  assert (NDc : List.NoDup (busy_slots X (xb_class b))).
  { apply NoDup_app_remove_l in QND. apply NoDup_app_remove_l in QND. exact QND. }
  pose proof (busy_of_uniqB X b INB NDc) as BO.
  destruct (CLS (xb_class b) HCB) as (_ & _ & (SLOTS & _) & (SHADOW & _)).
  pose proof (SLOTS (xb_slot b) KB) as SB. rewrite BO in SB.
  pose proof (SHADOW (xb_slot b) KB) as SH. rewrite BO in SH.
  pose proof (size_of_class_facts (xb_class b) HCB) as (SZ1 & SZ2).
  pose proof (slot_in_region L st (xb_class b) (xb_slot b) ltac:(clear - SZ1; lia) (proj1 Q1) KB) as (SL1 & SL2 & SL0).
  assert (SL2' : aslot_addr L (xb_class b) (xb_slot b) + size_of_class (xb_class b) <= afreearr L (xb_class b))
    by (unfold afreearr; clear - SL2 Q1 Q2; lia).
  eapply W6 with (X := x_busy_set X (l1 ++ l2)) (c := xb_class b) (ki := xb_slot b) (sj := sj) (lo := lo) (L := L)
    (st := st) (m := m).
  - unfold aslot_addr in SL2. unfold K_FREEARR_OFF in *. clear - SL2 Q1 Q2. nia.
  - exact ST.
  - exact ATL.
  - exact LO.
  - exact MI.
  - exact TP.
  - exact A0.
  - exact A1.
  - exact A2.
  - rewrite A3. unfold abatch_addr. rewrite BC. reflexivity.
  - exact KB.
  - exact LP.
  - exact RSTK.
  - intros st' X' RNG' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' LE EST LR LRB MU WM MI' ST' M3.
    pose proof LR as LR0. cbv zeta in LR0. destruct LR0 as (XC & _).
    assert (EB : x_busy X' = l1 ++ l2) by (destruct XC as [(_ & ->)|(_ & ->)]; reflexivity).
    destruct (lcdW_slot L (xb_class b) (xb_slot b) sp LCD_STK ALO HCB SL1 SL2' ltac:(clear - ATL LO; lia)) as (DS1 & DS2).
    assert (SJ : junk_at m' (aslot_addr L (xb_class b) (xb_slot b)) (size_of_class (xb_class b))).
    { unfold aslot_busy in SB. cbv zeta in SB. rewrite BS in SB.
      eapply junk_frame; [exact SB | exact MU | exact WM | intros _; exact DS1]. }
    assert (SSH : rw_cells asegs m' (shad (aslot_addr L (xb_class b) (xb_slot b)))
                    [CB (Z.to_nat (shlen (size_of_class (xb_class b))))
                        (slot_shadow_bytes (size_of_class (xb_class b)) None)]).
    { pose proof SH as SH0. destruct SH0 as [[[LEN _] _] _].
      rewrite <- (batch_shadow_none (size_of_class (xb_class b)) b BS LEN).
      eapply cells_frame; [exact SH | exact MU | exact WM |]. cbn [cells_size csize].
      rewrite Nat.add_0_r, Z2Nat.id by (apply shlen_nonneg; clear - SZ1; lia). exact DS2. }
    eapply K; [exact LE| exact EST| exact (xrec_one X X' b (l1 ++ l2) P EB NDc)| | exact MU| exact WM| exact MI'| exact ST'].
    subst st'.
    exact (drec_dealloc H RNG RNG' L st X ex m b (l1 ++ l2) X' m' sp LCD_STK DR HL P (or_intror BS) LE LR LRB SJ SSH
             (munch_weaken _ _ m m' (sub_fp_dW L (xb_class b) (xb_slot b) sp LCD_STK) MU) WM ltac:(clear - ATL LO; lia)).
Qed.

End CANSEC1.
