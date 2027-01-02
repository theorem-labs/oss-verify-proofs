                                                                                                             
                                    
                                                                                                                                                                        
                                                                                                           
                                                             
                                                                                                                    
                                                                                                                   
                              
                                              
                                                                                                                   
                                                        
                                                                                                                     
                                                                                                                     
                                                                                                                       
                                         
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem Cells Step Frame Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase A_j2pStk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

                                                                 
Fixpoint lin (e : zexp) : option (Z * list (nat * Z)) :=
  match e with
  | ZLit z => Some (z, [])
  | ZV n => Some (0, [(n, 1)])
  | ZAdd a b => match lin a, lin b with Some (c1, l1), Some (c2, l2) => Some (c1 + c2, l1 ++ l2) | _, _ => None end
  | ZMul a b => match lin a, lin b with
                | Some (c, []), Some (d, l) => Some (c * d, map (fun p => (fst p, c * snd p)) l)
                | Some (d, l), Some (c, []) => Some (d * c, map (fun p => (fst p, snd p * c)) l)
                | _, _ => None end
  | _ => None
  end.
Definition coef (l : list (nat * Z)) (n : nat) : Z :=
  fold_right (fun p acc => if Nat.eqb (fst p) n then snd p + acc else acc) 0 l.
Definition lf_eqb (f g : option (Z * list (nat * Z))) : bool :=
  match f, g with
  | Some (c, l), Some (d, k) =>
      Z.eqb c d && forallb (fun n => Z.eqb (coef l n) (coef k n)) (map fst l ++ map fst k)
  | _, _ => false
  end.

Definition find_mcell (a : zexp) (w : nat) (v : zexp) : option mfact :=
  find (fun f => match f with
                 | MCell a' w' v' => lf_eqb (lin a) (lin a') && Nat.eqb w w' && lf_eqb (lin v) (lin v')
                 | _ => false end) asan_mem_facts.

                                                                
Lemma rw_cells_conv8 : forall segs (m : mem) A A' x x', rw_cells segs m A [C8 (Z_to_bv 64 x)] -> A = A' -> x = x' ->
  rw_cells segs m A' [C8 (Z_to_bv 64 x')].
Proof. intros. subst. assumption. Qed.
Lemma rw_cells_conv4 : forall segs (m : mem) A A' x x', rw_cells segs m A [C4 (Z_to_bv 64 x)] -> A = A' -> x = x' ->
  rw_cells segs m A' [C4 (Z_to_bv 64 x')].
Proof. intros. subst. assumption. Qed.
Lemma rw_cells_conv1 : forall segs (m : mem) A A' x x', rw_cells segs m A [C1 (Z_to_bv 8 x)] -> A = A' -> x = x' ->
  rw_cells segs m A' [C1 (Z_to_bv 8 x')].
Proof. intros. subst. assumption. Qed.

                                                                        
Ltac reif V t :=
  lazymatch t with
  | ?a + ?b => let x := reif V a in let y := reif V b in constr:(ZAdd x y)
  | ?a - ?b => let x := reif V a in let y := reif V b in constr:(ZAdd x (ZMul (ZLit (-1)) y))
  | ?a * ?b => let x := reif V a in let y := reif V b in constr:(ZMul x y)
  | V ?n => constr:(ZV n)
  | _ => let z := eval vm_compute in t in constr:(ZLit z)
  end.

                                                                                     
Ltac jeq := first [ reflexivity | cbn [zv csize Z.of_nat Pos.of_succ_nat]; ring
                  | cbn [zv csize Z.of_nat Pos.of_succ_nat]; lia
                  | cbn [zv csize Z.of_nat Pos.of_succ_nat];
                    unfold D17b.DUAU.Tr2.AsanW.ABase.AINSTANCE, D17b.DUAU.Tr2.AsanW.ABase.ATSD, D17b.DUAU.Tr2.AsanW.ABase.ATP88, K_SPACE_SIZE, K_SPACE_EXTRA, K_REGION in *;
                    first [ring | lia] ].

                                                                                                  
Ltac jsym1 en inp w V m mo J :=
  lazymatch goal with
  | |- rw_cells _ _ ?A [?c] =>
      let a := reif V A in
      lazymatch c with
      | C8 (Z_to_bv 64 ?x) =>
          let ve := reif V x in
          let f := eval vm_compute in (find_mcell a 8 ve) in
          lazymatch f with Some ?F =>
            eapply rw_cells_conv8;
              [ exact (j_find en inp w V m mo J F ltac:(vm_compute; reflexivity)) | jeq | jeq ]
          end
      | C4 (Z_to_bv 64 ?x) =>
          let ve := reif V x in
          let f := eval vm_compute in (find_mcell a 4 ve) in
          lazymatch f with Some ?F =>
            eapply rw_cells_conv4;
              [ exact (j_find en inp w V m mo J F ltac:(vm_compute; reflexivity)) | jeq | jeq ]
          end
      | C1 (Z_to_bv 8 ?x) =>
          let ve := reif V x in
          let f := eval vm_compute in (find_mcell a 1 ve) in
          lazymatch f with Some ?F =>
            eapply rw_cells_conv1;
              [ exact (j_find en inp w V m mo J F ltac:(vm_compute; reflexivity)) | jeq | jeq ]
          end
      end
  end.
