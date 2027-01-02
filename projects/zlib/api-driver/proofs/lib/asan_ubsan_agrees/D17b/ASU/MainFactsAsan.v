                                                                                                                                                                                                                                                                                
                                                                                                                 
                                                                                                                 
                                                                                          
                                                                                                         
                                                                                                                  
                                                                                                                 
                                                                                                                   
                                                                                                                   
                                                                                                                  
                                                                                                                 
                                                                           
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainHint.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHoleStates. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupHSAsanNf2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupHSAsanNt2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHSChains. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExportGen.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

                                                                                            
Definition asan_hs2 (r : bool) (h : nat) : acs := AHS.get0 (if r then HS2_t else HS2_f) h.

Lemma asan_hs2_some : forall (m : list (nat * acs)) (h : nat),
  match AHS.hs_get m h with Some _ => true | None => false end = true -> AHS.hs_get m h = Some (AHS.get0 m h).
Proof. intros m h H. unfold AHS.get0. destruct (AHS.hs_get m h); [reflexivity | discriminate]. Qed.

Lemma asan_hs2_get : forall (r : bool) (h : nat), (h = 1 \/ h = 2)%nat -> AHC.HS2 r h = Some (asan_hs2 r h).
Proof.
  intros r h Hh. unfold AHC.HS2, asan_hs2. apply asan_hs2_some.
  destruct r, Hh as [-> | ->]; vm_compute; reflexivity.
Qed.

Module MFA4.
                                                                                                              
Definition expi (HLO HHI : Z) (hs : acs) (i0 len : nat) : list (mfact * N) :=
  let kn := kn_of hs in let VR := var_ranges kn in
  let fix go (l : list kentry) (i : N) : list (mfact * N) :=
    match l with
    | [] => []
    | K :: l' => match mfact_of kn K with
                 | Some f => if mj1 kn VR HLO HHI f K then (f, i) :: go l' (N.succ i) else go l' (N.succ i)
                 | None => go l' (N.succ i)
                 end
    end in
  go (firstn len (skipn i0 kn)) (N.of_nat i0).

Definition ex (r : bool) (h i0 len : nat) : list (mfact * N) := expi (img_lo BOTH) (img_hi BOTH) (asan_hs2 r h) i0 len.

Definition f1_0 : list (mfact * N) := Eval vm_compute in ex false 1 0 100.
Definition f1_1 : list (mfact * N) := Eval vm_compute in ex false 1 100 100.
Definition f1_2 : list (mfact * N) := Eval vm_compute in ex false 1 200 100.
Definition f1_3 : list (mfact * N) := Eval vm_compute in ex false 1 300 100.
Definition f1_4 : list (mfact * N) := Eval vm_compute in ex false 1 400 500.
Definition f1_5 : list (mfact * N) := Eval vm_compute in ex false 1 900 500.
Definition f1_6 : list (mfact * N) := Eval vm_compute in ex false 1 1400 1000000.
Definition f1 : list (mfact * N) := f1_0 ++ f1_1 ++ f1_2 ++ f1_3 ++ f1_4 ++ f1_5 ++ f1_6.

Definition f2_0 : list (mfact * N) := Eval vm_compute in ex false 2 0 100.
Definition f2_1 : list (mfact * N) := Eval vm_compute in ex false 2 100 100.
Definition f2_2 : list (mfact * N) := Eval vm_compute in ex false 2 200 100.
Definition f2_3 : list (mfact * N) := Eval vm_compute in ex false 2 300 100.
Definition f2_4 : list (mfact * N) := Eval vm_compute in ex false 2 400 500.
Definition f2_5 : list (mfact * N) := Eval vm_compute in ex false 2 900 500.
Definition f2_6 : list (mfact * N) := Eval vm_compute in ex false 2 1400 1000000.
Definition f2 : list (mfact * N) := f2_0 ++ f2_1 ++ f2_2 ++ f2_3 ++ f2_4 ++ f2_5 ++ f2_6.

Definition t1_0 : list (mfact * N) := Eval vm_compute in ex true 1 0 100.
Definition t1_1 : list (mfact * N) := Eval vm_compute in ex true 1 100 100.
Definition t1_2 : list (mfact * N) := Eval vm_compute in ex true 1 200 100.
Definition t1_3 : list (mfact * N) := Eval vm_compute in ex true 1 300 100.
Definition t1_4 : list (mfact * N) := Eval vm_compute in ex true 1 400 500.
Definition t1_5 : list (mfact * N) := Eval vm_compute in ex true 1 900 500.
Definition t1_6 : list (mfact * N) := Eval vm_compute in ex true 1 1400 1000000.
Definition t1 : list (mfact * N) := t1_0 ++ t1_1 ++ t1_2 ++ t1_3 ++ t1_4 ++ t1_5 ++ t1_6.

Definition t2_0 : list (mfact * N) := Eval vm_compute in ex true 2 0 100.
Definition t2_1 : list (mfact * N) := Eval vm_compute in ex true 2 100 100.
Definition t2_2 : list (mfact * N) := Eval vm_compute in ex true 2 200 100.
Definition t2_3 : list (mfact * N) := Eval vm_compute in ex true 2 300 100.
Definition t2_4 : list (mfact * N) := Eval vm_compute in ex true 2 400 500.
Definition t2_5 : list (mfact * N) := Eval vm_compute in ex true 2 900 500.
Definition t2_6 : list (mfact * N) := Eval vm_compute in ex true 2 1400 1000000.
Definition t2 : list (mfact * N) := t2_0 ++ t2_1 ++ t2_2 ++ t2_3 ++ t2_4 ++ t2_5 ++ t2_6.

                                                                                                          
Fixpoint find_win (W : nat) (f : mfact) (l : list (mfact * N)) : option (N * list (mfact * N)) :=
  match W, l with
  | O, _ => None
  | _, [] => None
  | S W', (g, i) :: l' => if mfact_eqb f g then Some (i, l') else find_win W' f l'
  end.
Definition find_any (f : mfact) (rest full : list (mfact * N)) : option (N * list (mfact * N)) :=
  match find_win 64 f rest with Some p => Some p | None => find_win (length full) f full end.
Fixpoint look (fs : list mfact) (rest full : list (mfact * N)) : list (option N) :=
  match fs with
  | [] => []
  | f :: fs' => match find_any f rest full with
                | Some (i, rest') => Some i :: look fs' rest' full
                | None => None :: look fs' rest full
                end
  end.

Definition f1_in_f2 : list (option N) := Eval vm_compute in look (map fst f1) f2 f2.
Definition f1_in_t1 : list (option N) := Eval vm_compute in look (map fst f1) t1 t1.
Definition f1_in_t2 : list (option N) := Eval vm_compute in look (map fst f1) t2 t2.
Definition f2_in_f1 : list (option N) := Eval vm_compute in look (map fst f2) f1 f1.
Definition f2_in_t1 : list (option N) := Eval vm_compute in look (map fst f2) t1 t1.
Definition f2_in_t2 : list (option N) := Eval vm_compute in look (map fst f2) t2 t2.

Fixpoint zip4 {A B C D : Type} (la : list A) (lb : list B) (lc : list C) (ld : list D) : list (A * B * C * D) :=
  match la, lb, lc, ld with
  | a :: la', b :: lb', c :: lc', d :: ld' => (a, b, c, d) :: zip4 la' lb' lc' ld'
  | _, _, _, _ => []
  end.
Definition row : Type := mfact * N * option N * option N * option N.
Definition r_f (x : row) : mfact := fst (fst (fst (fst x))).
Definition r_i (x : row) : N := snd (fst (fst (fst x))).
Definition r_a (x : row) : option N := snd (fst (fst x)).
Definition r_b (x : row) : option N := snd (fst x).
Definition r_c (x : row) : option N := snd x.
Definition is_some (o : option N) : bool := match o with Some _ => true | None => false end.
Definition dN (o : option N) : N := match o with Some i => i | None => 0%N end.

                                                                                                     
                                                                                                       
Definition rows1 : list row := zip4 f1 f1_in_f2 f1_in_t1 f1_in_t2.
Definition rows2 : list row := zip4 f2 f2_in_f1 f2_in_t1 f2_in_t2.
Definition common_rows : list row := filter (fun x => is_some (r_a x) && is_some (r_b x) && is_some (r_c x)) rows1.
Definition w1_rows : list row := filter (fun x => is_some (r_b x) && negb (is_some (r_a x) && is_some (r_c x))) rows1.
Definition w2_rows : list row := filter (fun x => is_some (r_c x) && negb (is_some (r_a x) && is_some (r_b x))) rows2.
                                                                                       
Definition mf_0 : list mfact := Eval vm_compute in map r_f (firstn 400 common_rows).
Definition mf_1 : list mfact := Eval vm_compute in map r_f (firstn 400 (skipn 400 common_rows)).
Definition mf_2 : list mfact := Eval vm_compute in map r_f (firstn 400 (skipn 800 common_rows)).
Definition mf_3 : list mfact := Eval vm_compute in map r_f (skipn 1200 common_rows).

                                                                                                              
Definition pexi (hs : acs) : list (pfact * N) :=
  let kn := kn_of hs in let VR := var_ranges kn in
  let fix go (l : list kentry) (i : N) : list (pfact * N) :=
    match l with
    | [] => []
    | K :: l' => match pfact_of K with
                 | Some f => if pj1 VR f K then (f, i) :: go l' (N.succ i) else go l' (N.succ i)
                 | None => go l' (N.succ i)
                 end
    end in
  go kn 0%N.
Definition dedupi (l : list (pfact * N)) : list (pfact * N) :=
  rev (fold_left (fun acc x => if existsb (fun y => pfact_eqb (fst x) (fst y)) acc then acc else x :: acc) l []).
Definition pi_f1 : list (pfact * N) := Eval vm_compute in dedupi (pexi (asan_hs2 false 1)).
Definition pi_f2 : list (pfact * N) := Eval vm_compute in dedupi (pexi (asan_hs2 false 2)).
Definition pi_t1 : list (pfact * N) := Eval vm_compute in dedupi (pexi (asan_hs2 true 1)).
Definition pi_t2 : list (pfact * N) := Eval vm_compute in dedupi (pexi (asan_hs2 true 2)).
Definition pf1 : list pfact := map fst pi_f1.
Definition pf2 : list pfact := map fst pi_f2.
Definition pt1 : list pfact := map fst pi_t1.
Definition pt2 : list pfact := map fst pi_t2.
Definition plook (fs : list pfact) (l : list (pfact * N)) : list N :=
  map (fun f => match find (fun y => pfact_eqb f (fst y)) l with Some y => snd y | None => 0%N end) fs.
Definition interP (l1 l2 : list pfact) : list pfact := filter (fun f => existsb (pfact_eqb f) l2) l1.
Definition minusP (l1 l2 : list pfact) : list pfact := filter (fun f => negb (existsb (pfact_eqb f) l2)) l1.
End MFA4.

Definition asan_mem_facts : list mfact := MFA4.mf_0 ++ MFA4.mf_1 ++ MFA4.mf_2 ++ MFA4.mf_3.
Definition asan_pure_facts : list pfact := Eval vm_compute in
  MFA4.interP (MFA4.interP (MFA4.interP MFA4.pf1 MFA4.pf2) MFA4.pt1) MFA4.pt2.
Definition asan_mem_facts_w1 : list mfact := Eval vm_compute in map MFA4.r_f MFA4.w1_rows.
Definition asan_mem_facts_w2 : list mfact := Eval vm_compute in map MFA4.r_f MFA4.w2_rows.
Definition asan_pure_facts_w1 : list pfact := Eval vm_compute in
  MFA4.minusP (MFA4.interP MFA4.pf1 MFA4.pt1) asan_pure_facts.
Definition asan_pure_facts_w2 : list pfact := Eval vm_compute in
  MFA4.minusP (MFA4.interP MFA4.pf2 MFA4.pt2) asan_pure_facts.

Definition asan_vis_app : list (zexp * zexp) := Eval vm_compute in vis_of (a_vis (asan_hs2 false 1)).
Definition asan_ghost : list (zexp * zexp) := Eval vm_compute in vis_of (a_ghost (asan_hs2 false 1)).
Definition asan_vis : list (zexp * zexp) := asan_vis_app ++ asan_ghost.

Definition asan_ledger : list lentry := Eval vm_compute in ledger_of (a_maps (asan_hs2 false 1)).
                                                                                                                     
Definition asan_windows : list (zexp * Z * zexp * Z) := Eval vm_compute in windows_of (a_maps (asan_hs2 false 1)).

Definition asan_totsz : Z := Eval vm_compute in a_totsz (asan_hs2 false 1).
Definition asan_ylo : Z := Eval vm_compute in a_ylo (asan_hs2 false 1).
Definition asan_eager : Z := Eval vm_compute in a_eager (asan_hs2 false 1).
Definition asan_abytes : Z := Eval vm_compute in a_abytes (asan_hs2 false 1).

                                                                                                        
Definition asan_mem_hints_w1 : list N := Eval vm_compute in
  map MFA4.r_i MFA4.common_rows ++ map MFA4.r_i MFA4.w1_rows.
Definition asan_mem_hints_w1_t : list N := Eval vm_compute in
  map (fun x => MFA4.dN (MFA4.r_b x)) (MFA4.common_rows ++ MFA4.w1_rows).
Lemma asan_mem_facts_justified_w1_f :
  forallb (mjustify (s_know (a_ss (asan_hs2 false 1))) (var_ranges (s_know (a_ss (asan_hs2 false 1)))) (img_lo BOTH) (img_hi BOTH)) (asan_mem_facts ++ asan_mem_facts_w1) = true.
Proof. apply (mjust_hints_sound _ _ _ _ _ asan_mem_hints_w1). vm_cast_no_check (@eq_refl bool true). Qed.
Lemma asan_mem_facts_justified_w1_t :
  forallb (mjustify (s_know (a_ss (asan_hs2 true 1))) (var_ranges (s_know (a_ss (asan_hs2 true 1)))) (img_lo BOTH) (img_hi BOTH)) (asan_mem_facts ++ asan_mem_facts_w1) = true.
Proof. apply (mjust_hints_sound _ _ _ _ _ asan_mem_hints_w1_t). vm_cast_no_check (@eq_refl bool true). Qed.
Lemma asan_mem_facts_justified_w1 : forall r : bool,
  forallb (mjustify (s_know (a_ss (asan_hs2 r 1))) (var_ranges (s_know (a_ss (asan_hs2 r 1)))) (img_lo BOTH) (img_hi BOTH)) (asan_mem_facts ++ asan_mem_facts_w1) = true.
Proof. intros [|]; [exact asan_mem_facts_justified_w1_t | exact asan_mem_facts_justified_w1_f]. Qed.
Definition asan_pure_hints_w1 : list N := Eval vm_compute in MFA4.plook (asan_pure_facts ++ asan_pure_facts_w1) MFA4.pi_f1.
Definition asan_pure_hints_w1_t : list N := Eval vm_compute in MFA4.plook (asan_pure_facts ++ asan_pure_facts_w1) MFA4.pi_t1.
Lemma asan_pure_facts_justified_w1_f :
  forallb (pjustify (s_know (a_ss (asan_hs2 false 1))) (var_ranges (s_know (a_ss (asan_hs2 false 1))))) (asan_pure_facts ++ asan_pure_facts_w1) = true.
Proof. apply (pjust_hints_sound _ _ _ asan_pure_hints_w1). vm_cast_no_check (@eq_refl bool true). Qed.
Lemma asan_pure_facts_justified_w1_t :
  forallb (pjustify (s_know (a_ss (asan_hs2 true 1))) (var_ranges (s_know (a_ss (asan_hs2 true 1))))) (asan_pure_facts ++ asan_pure_facts_w1) = true.
Proof. apply (pjust_hints_sound _ _ _ asan_pure_hints_w1_t). vm_cast_no_check (@eq_refl bool true). Qed.
Lemma asan_pure_facts_justified_w1 : forall r : bool,
  forallb (pjustify (s_know (a_ss (asan_hs2 r 1))) (var_ranges (s_know (a_ss (asan_hs2 r 1))))) (asan_pure_facts ++ asan_pure_facts_w1) = true.
Proof. intros [|]; [exact asan_pure_facts_justified_w1_t | exact asan_pure_facts_justified_w1_f]. Qed.
Lemma asan_vis_justified_w1 : forall r : bool,
  vis_match (var_ranges (s_know (a_ss (asan_hs2 r 1)))) (a_vis (asan_hs2 r 1)) asan_vis_app = true /\ vis_match (var_ranges (s_know (a_ss (asan_hs2 r 1)))) (a_ghost (asan_hs2 r 1)) asan_ghost = true.
Proof. intros [|]; split; vm_cast_no_check (@eq_refl bool true). Qed.
Lemma asan_ledger_justified_w1 : forall r : bool,
  ledger_xmatch (var_ranges (s_know (a_ss (asan_hs2 r 1)))) (a_maps (asan_hs2 r 1)) asan_ledger = true.
Proof. intros [|]; vm_cast_no_check (@eq_refl bool true). Qed.
Lemma asan_windows_justified_w1 : forall r : bool,
  windows_xmatch (var_ranges (s_know (a_ss (asan_hs2 r 1)))) (a_maps (asan_hs2 r 1)) asan_windows = true.
Proof. intros [|]; vm_cast_no_check (@eq_refl bool true). Qed.
Lemma asan_consts_w1 : forall r : bool,
  a_totsz (asan_hs2 r 1) = asan_totsz /\ a_ylo (asan_hs2 r 1) = asan_ylo /\ a_eager (asan_hs2 r 1) = asan_eager /\ a_abytes (asan_hs2 r 1) = asan_abytes.
Proof. intros [|]; repeat split; vm_compute; reflexivity. Qed.

                                                                                                        
Definition asan_mem_hints_w2 : list N := Eval vm_compute in
  map (fun x => MFA4.dN (MFA4.r_a x)) MFA4.common_rows ++ map MFA4.r_i MFA4.w2_rows.
Definition asan_mem_hints_w2_t : list N := Eval vm_compute in
  map (fun x => MFA4.dN (MFA4.r_c x)) (MFA4.common_rows ++ MFA4.w2_rows).
Lemma asan_mem_facts_justified_w2_f :
  forallb (mjustify (s_know (a_ss (asan_hs2 false 2))) (var_ranges (s_know (a_ss (asan_hs2 false 2)))) (img_lo BOTH) (img_hi BOTH)) (asan_mem_facts ++ asan_mem_facts_w2) = true.
Proof. apply (mjust_hints_sound _ _ _ _ _ asan_mem_hints_w2). vm_cast_no_check (@eq_refl bool true). Qed.
Lemma asan_mem_facts_justified_w2_t :
  forallb (mjustify (s_know (a_ss (asan_hs2 true 2))) (var_ranges (s_know (a_ss (asan_hs2 true 2)))) (img_lo BOTH) (img_hi BOTH)) (asan_mem_facts ++ asan_mem_facts_w2) = true.
Proof. apply (mjust_hints_sound _ _ _ _ _ asan_mem_hints_w2_t). vm_cast_no_check (@eq_refl bool true). Qed.
Lemma asan_mem_facts_justified_w2 : forall r : bool,
  forallb (mjustify (s_know (a_ss (asan_hs2 r 2))) (var_ranges (s_know (a_ss (asan_hs2 r 2)))) (img_lo BOTH) (img_hi BOTH)) (asan_mem_facts ++ asan_mem_facts_w2) = true.
Proof. intros [|]; [exact asan_mem_facts_justified_w2_t | exact asan_mem_facts_justified_w2_f]. Qed.
Definition asan_pure_hints_w2 : list N := Eval vm_compute in MFA4.plook (asan_pure_facts ++ asan_pure_facts_w2) MFA4.pi_f2.
Definition asan_pure_hints_w2_t : list N := Eval vm_compute in MFA4.plook (asan_pure_facts ++ asan_pure_facts_w2) MFA4.pi_t2.
Lemma asan_pure_facts_justified_w2_f :
  forallb (pjustify (s_know (a_ss (asan_hs2 false 2))) (var_ranges (s_know (a_ss (asan_hs2 false 2))))) (asan_pure_facts ++ asan_pure_facts_w2) = true.
Proof. apply (pjust_hints_sound _ _ _ asan_pure_hints_w2). vm_cast_no_check (@eq_refl bool true). Qed.
Lemma asan_pure_facts_justified_w2_t :
  forallb (pjustify (s_know (a_ss (asan_hs2 true 2))) (var_ranges (s_know (a_ss (asan_hs2 true 2))))) (asan_pure_facts ++ asan_pure_facts_w2) = true.
Proof. apply (pjust_hints_sound _ _ _ asan_pure_hints_w2_t). vm_cast_no_check (@eq_refl bool true). Qed.
Lemma asan_pure_facts_justified_w2 : forall r : bool,
  forallb (pjustify (s_know (a_ss (asan_hs2 r 2))) (var_ranges (s_know (a_ss (asan_hs2 r 2))))) (asan_pure_facts ++ asan_pure_facts_w2) = true.
Proof. intros [|]; [exact asan_pure_facts_justified_w2_t | exact asan_pure_facts_justified_w2_f]. Qed.
Lemma asan_vis_justified_w2 : forall r : bool,
  vis_match (var_ranges (s_know (a_ss (asan_hs2 r 2)))) (a_vis (asan_hs2 r 2)) asan_vis_app = true /\ vis_match (var_ranges (s_know (a_ss (asan_hs2 r 2)))) (a_ghost (asan_hs2 r 2)) asan_ghost = true.
Proof. intros [|]; split; vm_cast_no_check (@eq_refl bool true). Qed.
Lemma asan_ledger_justified_w2 : forall r : bool,
  ledger_xmatch (var_ranges (s_know (a_ss (asan_hs2 r 2)))) (a_maps (asan_hs2 r 2)) asan_ledger = true.
Proof. intros [|]; vm_cast_no_check (@eq_refl bool true). Qed.
Lemma asan_windows_justified_w2 : forall r : bool,
  windows_xmatch (var_ranges (s_know (a_ss (asan_hs2 r 2)))) (a_maps (asan_hs2 r 2)) asan_windows = true.
Proof. intros [|]; vm_cast_no_check (@eq_refl bool true). Qed.
Lemma asan_consts_w2 : forall r : bool,
  a_totsz (asan_hs2 r 2) = asan_totsz /\ a_ylo (asan_hs2 r 2) = asan_ylo /\ a_eager (asan_hs2 r 2) = asan_eager /\ a_abytes (asan_hs2 r 2) = asan_abytes.
Proof. intros [|]; repeat split; vm_compute; reflexivity. Qed.

                                         
Definition asan_export_sizes : list nat := Eval vm_compute in
  [length asan_mem_facts; length asan_mem_facts_w1; length asan_mem_facts_w2; length asan_pure_facts;
   length asan_pure_facts_w1; length asan_pure_facts_w2; length asan_vis_app; length asan_ghost; length asan_ledger].
Print asan_export_sizes.
