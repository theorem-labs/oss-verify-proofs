                                                                                                                        
                                                                                                                       
                                                                                                                        
                                                      
                                                                                                                    
                                                                                                              
                                                                                                   
                                                                                       
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require MainEntry.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require A_j2pBase A_j2pFldC.
Import ListNotations.
Open Scope Z_scope.

                               
Lemma noacc_pos_of : forall mo,
  Forall (fun iv => 0 < bv_unsigned (snd iv)) (vm_noaccess (m_vmmaps mo)) ->
  forall a n, In (a, n) (vm_noaccess (m_vmmaps mo)) -> 0 < bv_unsigned n.
Proof. intros mo H a n Hin. exact (proj1 (Forall_forall _ _) H (a, n) Hin). Qed.

                            
Lemma lazy_al_of : forall mo,
  Forall (fun iv => bv_unsigned (fst iv) mod 4096 = 0 /\ bv_unsigned (snd iv) mod 4096 = 0) (m_vm_lazy mo) ->
  forall q, In q (m_vm_lazy mo) -> bv_unsigned (fst q) mod 4096 = 0 /\ bv_unsigned (snd q) mod 4096 = 0.
Proof. intros mo H q Hin. exact (proj1 (Forall_forall _ _) H q Hin). Qed.

                                                                                               
Lemma lazy_owned_of : forall mo,
  (forall z, in_ivs z (m_vm_lazy mo) -> in_ivs z (vm_maps (m_vmmaps mo))) ->
  forall p, page_in_ranges p (m_vm_lazy mo) = true ->
    exists b s, In (b, s) (vm_maps (m_vmmaps mo)) /\ bv_unsigned b < bv_unsigned p + page_size
                /\ bv_unsigned p < bv_unsigned b + bv_unsigned s.
Proof.
  intros mo LZ p Hp. unfold page_in_ranges in Hp. apply existsb_exists in Hp as (r & Hr & Hlo).
  apply andb_prop in Hlo as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
  assert (PS : page_size = 4096) by reflexivity.
  assert (Lz : in_ivs (bv_unsigned p) (m_vm_lazy mo)) by (exists r; split; [exact Hr | lia]).
  destruct (LZ _ Lz) as ([b s] & Hin & Hb). cbn [fst snd] in Hb.
  exists b, s. split; [exact Hin|]. lia.
Qed.

                                                                                                         
Lemma sp_noacc_of : forall mo B N W,
  0 <= B -> B + N <= 18446744073709551616 ->
  (forall a : word, B <= bv_unsigned a < B + N ->
     ((W <= bv_unsigned a < W + 4096) <-> ~ in_ivs (bv_unsigned a) (vm_noaccess (m_vmmaps mo)))
     /\ (W <= bv_unsigned a < W + 4096 -> page_in_ranges (page_base a) (m_vm_lazy mo) = false)) ->
  forall a, B <= a < B + N -> (W <= a < W + 4096 <-> ~ in_ivs a (vm_noaccess (m_vmmaps mo))).
Proof.
  intros mo B N W HB HBN WIN a Ha.
  assert (U : bv_unsigned (wa a) = a) by (apply wa_unsigned; change (2 ^ 64) with 18446744073709551616; lia).
  destruct (WIN (wa a) ltac:(rewrite U; exact Ha)) as [E _]. rewrite U in E. exact E.
Qed.

Lemma sp_nolazy_of : forall mo B N W,
  0 <= B -> B + N <= 18446744073709551616 -> B <= W -> W + 4096 <= B + N ->
  (forall a : word, B <= bv_unsigned a < B + N ->
     ((W <= bv_unsigned a < W + 4096) <-> ~ in_ivs (bv_unsigned a) (vm_noaccess (m_vmmaps mo)))
     /\ (W <= bv_unsigned a < W + 4096 -> page_in_ranges (page_base a) (m_vm_lazy mo) = false)) ->
  forall a, W <= a < W + 4096 -> page_in_ranges (page_base (Z_to_bv 64 a)) (m_vm_lazy mo) = false.
Proof.
  intros mo B N W HB HBN HW1 HW2 WIN a Ha.
  assert (U : bv_unsigned (wa a) = a) by (apply wa_unsigned; change (2 ^ 64) with 18446744073709551616; lia).
  destruct (WIN (wa a) ltac:(rewrite U; lia)) as [_ L]. apply L. rewrite U. exact Ha.
Qed.

                                                                                                                       
Lemma al_space_beg_jL : forall usp V U,
  D17b.DUAU.Tr2.AsanW.ABase.al_space_beg (D17b.ASU.A_j2pBase.jL usp V U) = 4096 * (V 208%nat - V 209%nat) + 0x10000.
Proof. intros. reflexivity. Qed.

                                                                          
Theorem start_factsA : forall en inp w V m mo, D17b.ASU.A_j2pBase.j2at en inp w V m mo ->
  (forall a, 4096 * V 208%nat <= a < 4096 * V 208%nat + 137439023104 ->
     (4096 * (V 208%nat - V 209%nat) + 0x10000 + 2 ^ 37 <= a < 4096 * (V 208%nat - V 209%nat) + 0x10000 + 2 ^ 37 + 0x1000
      <-> ~ in_ivs a (vm_noaccess (m_vmmaps mo))))
  /\ (forall a, 4096 * (V 208%nat - V 209%nat) + 0x10000 + 2 ^ 37 <= a < 4096 * (V 208%nat - V 209%nat) + 0x10000 + 2 ^ 37 + 0x1000 ->
        page_in_ranges (page_base (Z_to_bv 64 a)) (m_vm_lazy mo) = false)
  /\ (forall p, page_in_ranges p (m_vm_lazy mo) = true ->
        exists b s, In (b, s) (vm_maps (m_vmmaps mo)) /\ bv_unsigned b < bv_unsigned p + page_size
                    /\ bv_unsigned p < bv_unsigned b + bv_unsigned s)
  /\ (forall a n, In (a, n) (vm_noaccess (m_vmmaps mo)) -> 0 < bv_unsigned n)
  /\ (forall q, In q (m_vm_lazy mo) -> bv_unsigned (fst q) mod 4096 = 0 /\ bv_unsigned (snd q) mod 4096 = 0).
Proof.
  intros en inp w V m mo J.
  pose proof (D17b.ASU.A_j2pBase.j_mod _ _ _ _ _ _ J) as AM.
  pose proof (D17b.ASU.A_j2pBase.j_pf _ _ _ _ _ _ J) as PF. apply Forall_app in PF as [PF _].
  assert (P208 : 4295491576 <= V 208%nat <= 34326181871).
  { exact (D17b.ASU.A_j2pFldC.pfact_find V _ (PVar 208 4295491576 34326181871)
             (D17b.ASU.A_j2pFldC.j_pfc en inp w V m mo J) ltac:(vm_compute; reflexivity)). }
  assert (P209 : 0 <= V 209%nat <= 15).
  { exact (D17b.ASU.A_j2pFldC.pfact_find V _ (PVar 209 0 15)
             (D17b.ASU.A_j2pFldC.j_pfc en inp w V m mo J) ltac:(vm_compute; reflexivity)). }
  pose proof (proj1 (Forall_forall _ _) (D17b.ASU.MainEntry.am_win _ _ _ _ AM)
                (ZMul (ZLit 4096) (ZV 208), 137439023104,
                 ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 208)) (ZMul (ZLit (-4096)) (ZV 209))) (ZLit 137439019008), 4096)
                ltac:(unfold asan_windows; left; reflexivity)) as WD.
  cbn [win_entry_den zv] in WD.
  set (W := 4096 * V 208%nat + -4096 * V 209%nat + 137439019008) in WD.
  assert (EW : 4096 * (V 208%nat - V 209%nat) + 0x10000 + 2 ^ 37 = W) by (unfold W; change (2 ^ 37) with 137438953472; lia).
  assert (HB : 0 <= 4096 * V 208%nat) by lia.
  assert (HBN : 4096 * V 208%nat + 137439023104 <= 18446744073709551616) by lia.
  assert (HW1 : 4096 * V 208%nat <= W) by (unfold W; lia).
  assert (HW2 : W + 4096 <= 4096 * V 208%nat + 137439023104) by (unfold W; lia).
  rewrite EW. change 0x1000 with 4096.
  split; [| split; [| split; [| split]]].
  - exact (sp_noacc_of mo _ _ W HB HBN WD).
  - exact (sp_nolazy_of mo _ _ W HB HBN HW1 HW2 WD).
  - exact (lazy_owned_of mo (D17b.ASU.MainEntry.am_lzsub _ _ _ _ AM)).
  - exact (noacc_pos_of mo (D17b.ASU.MainEntry.am_napos _ _ _ _ AM)).
  - exact (lazy_al_of mo (D17b.ASU.MainEntry.am_lzal _ _ _ _ AM)).
Qed.
