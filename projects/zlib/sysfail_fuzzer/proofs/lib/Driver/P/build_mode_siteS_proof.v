(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr AddrEval InitMem.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg DPSImgFacts SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import build_mode_siteS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
 
Local Lemma rc256 : forall (f g : Z -> Z), forallb (fun i => Z.eqb (f (Z.of_nat i)) (g (Z.of_nat i))) (seq 0 256) = true ->
  forall y, 0 <= y < 256 -> f y = g y.
Proof.
  intros f g H y Hy. rewrite forallb_forall in H. specialize (H (Z.to_nat y)). rewrite in_seq in H.
  rewrite Z2Nat.id in H by lia. apply Z.eqb_eq. apply H. lia.
Qed.

 
Local Ltac fold_byte b Ry t rhs :=
  let E := fresh "E" in
  assert (E : t = rhs) by (clear - Ry; revert Ry; generalize (bv_unsigned b); apply rc256; vm_compute; reflexivity);
  rewrite E; clear E.

 
Local Ltac zb := first [ zstep | let B := fresh "B" in br_t B; clear B | let B := fresh "B" in br_f B; clear B ].

Local Lemma unsigned_lit8 : forall x, 0 <= x < 256 -> bv_unsigned (Z_to_bv 8 x) = x.
Proof. intros x H. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8)%Z with 256. apply Z.mod_small. exact H. Qed.

 
Local Lemma lts_small : forall a b, 0 <= a < 2^63 -> 0 <= b < 2^63 -> bv_lts (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold bv_lts. rewrite !bv_signed_small; rewrite ?unsigned_lit by lia; [reflexivity| lia| lia].
Qed.

Local Lemma nth_error_firstn' {A} : forall (l : list A) n i, (i < n)%nat -> nth_error (firstn n l) i = nth_error l i.
Proof.
  induction l as [|a l IH]; intros n i H; destruct n as [|n]; try lia.
  - destruct i; reflexivity.
  - destruct i as [|i]; [reflexivity|]. cbn. apply IH. lia.
Qed.

Local Lemma firstn_S_snoc {A} : forall (l : list A) i d, (i < length l)%nat -> firstn (S i) l = firstn i l ++ [nth i l d].
Proof.
  induction l as [|a l IH]; intros i d H; cbn in H; [lia|].
  destruct i as [|i]; [reflexivity|]. cbn [firstn nth]. rewrite (IH i d) by lia. reflexivity.
Qed.

 
Local Definition gz_step (rw ch : Z) : Z :=
  if ch =? 114 then DslZlibS.GZ_R else if (ch =? 119) || (ch =? 97) then DslZlibS.GZ_W else rw.
Local Lemma gz_rw_snoc : forall l c, ZArmsD.gz_rw (l ++ [c]) = gz_step (ZArmsD.gz_rw l) c.
Proof. intros l c. unfold ZArmsD.gz_rw. rewrite fold_left_app. reflexivity. Qed.

 
Local Lemma mode_byte : forall (s : list Z) (cur : list byte) i,
  firstn (S (length s)) cur = Stdio.to_bytes (s ++ [0]) -> (i <= length s)%nat ->
  nth_error cur i = Some (Z_to_bv 8 (nth i (s ++ [0]) 0)).
Proof.
  intros s cur i PRE Hi. rewrite <- (nth_error_firstn' cur (S (length s)) i) by lia. rewrite PRE.
  unfold Stdio.to_bytes. rewrite nth_error_map. rewrite (nth_error_nth' (s ++ [0]) 0); [reflexivity|].
  rewrite length_app. cbn. lia.
Qed.



Local Lemma skipn_nth_cons {A} : forall (l : list A) j d, (j < length l)%nat -> skipn j l = nth j l d :: skipn (S j) l.
Proof. induction l as [|a l IH]; intros j d H; cbn in H; [lia|]. destruct j as [|j]; [reflexivity|]. cbn. apply IH. lia. Qed.

Local Lemma cb8_split : forall m A (cur : list byte) (j : nat), length cur = 8%nat -> (j < 8)%nat -> rw_cells psegsS m A [CB 8 cur] ->
  rw_cells psegsS m A [CB j (firstn j cur)] /\ rw_cells psegsS m (A + Z.of_nat j) [CB 1 [nth j cur (Z_to_bv 8 0)]]
  /\ rw_cells psegsS m (A + Z.of_nat j + 1) [CB (7 - j) (skipn (S j) cur)].
Proof.
  intros m A cur j L J H.
  assert (E : cur = firstn j cur ++ nth j cur (Z_to_bv 8 0) :: skipn (S j) cur)
    by (rewrite <- (skipn_nth_cons cur j (Z_to_bv 8 0)) by lia; symmetry; apply firstn_skipn).
  assert (H3 : rw_cells psegsS m A ([CB j (firstn j cur)] ++ [CB 1 [nth j cur (Z_to_bv 8 0)]] ++ [CB (7 - j) (skipn (S j) cur)])).
  { eapply rw_cells_recast; [exact H| | | ].
    - cbn. rewrite length_firstn, length_skipn. repeat split; lia.
    - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. cbn [app]. symmetry. exact E.
    - cbn. lia. }
  apply rw_cells_app in H3 as [H1 H23]. apply rw_cells_app in H23 as [H2 H4].
  cbn [cells_size csize] in H2, H4. rewrite Nat.add_0_r in H2, H4. change (Z.of_nat 1) with 1 in H4.
  split; [exact H1|]. split; [exact H2| exact H4].
Qed.

 
Local Lemma cb8_merge : forall m A (pre post : list byte) (x : byte) (a b : nat), length pre = a -> length post = b -> (a + 1 + b = 8)%nat ->
  rw_cells psegsS m A [CB a pre] -> rw_cells psegsS m (A + Z.of_nat a) [C1 x] -> rw_cells psegsS m (A + Z.of_nat a + 1) [CB b post] ->
  rw_cells psegsS m A [CB 8 (pre ++ x :: post)].
Proof.
  intros m A pre post x a b La Lb S H1 H2 H3.
  assert (H : rw_cells psegsS m A ([CB a pre] ++ [C1 x] ++ [CB b post])).
  { apply rw_cells_app. split; [exact H1|]. cbn [cells_size csize]. rewrite Nat.add_0_r.
    apply rw_cells_app. split; [exact H2|]. cbn [cells_size csize]. change (Z.of_nat (1 + 0)) with 1. exact H3. }
  eapply rw_cells_recast; [exact H| | | ].
  - cbn. rewrite length_app. cbn. split; [lia| exact I].
  - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
  - cbn. lia.
Qed.

 
 
 


Lemma bm_scan : forall (Q : machine_state -> Prop) (s : list Z) (cur : list byte) (pmode prw : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsS m pmode [CB 8 cur] -> length cur = 8%nat -> firstn (S (length s)) cur = Stdio.to_bytes (s ++ [0]) ->
  (length s <= 7)%nat -> Forall (fun c => 0 < c < 256) s -> mem_inv psegsS m -> (pmode + 8 <= prw \/ prw + 4 <= pmode) ->
  (forall (m' : word -> option byte) (y10 y17 : word),
     rw_cells psegsS m' pmode [CB 8 cur] -> rw_cells psegsS m' prw [C4 (Z_to_bv 64 (ZArmsD.gz_rw s))] ->
     munch [(prw, prw + 4)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 (Z_to_bv 64 pmode) (Z_to_bv 64 prw) (Z_to_bv 64 113) (Z_to_bv 64 97)
                          (Z_to_bv 64 114) (Z_to_bv 64 119) y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (ret_pc x1) fc None m' (seg_rom psegsS))) ->
  forall (i : nat) (x17 : word), (i <= length s)%nat ->
  rw_cells psegsS m prw [C4 (Z_to_bv 64 (ZArmsD.gz_rw (firstn i s)))] ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (Z.of_nat i)) (Z_to_bv 64 pmode) (Z_to_bv 64 prw) (Z_to_bv 64 113)
                       (Z_to_bv 64 97) (Z_to_bv 64 114) (Z_to_bv 64 119) x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrPS.f_build_mode + 0x16c))) fc None m (seg_rom psegsS)).
Proof.
  intros Q s cur pmode prw m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    MC CL PRE SL SB MI D K.
  pose proof (rw_cells_bound psegsS m pmode [CB 8 cur] MC) as MB. cbn [cells_size csize] in MB.
  assert (MAIN : forall r i (mc : word -> option byte) (x17 : word), (length s - i = r)%nat -> (i <= length s)%nat ->
     rw_cells psegsS mc pmode [CB 8 cur] -> rw_cells psegsS mc prw [C4 (Z_to_bv 64 (ZArmsD.gz_rw (firstn i s)))] ->
     munch [(prw, prw + 4)] m mc -> wmono psegsS m mc -> mem_inv psegsS mc ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (Z.of_nat i)) (Z_to_bv 64 pmode) (Z_to_bv 64 prw) (Z_to_bv 64 113)
                          (Z_to_bv 64 97) (Z_to_bv 64 114) (Z_to_bv 64 119) x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 (addr! (AddrPS.f_build_mode + 0x16c))) fc None mc (seg_rom psegsS))).
  { induction r as [|r IH]; intros i mc x17 Er Ei MCc RCc MUc WMc MIc.
    -  
      assert (EI : i = length s) by lia. subst i.
      pose proof (mode_byte s cur (length s) PRE ltac:(lia)) as NB.
      rewrite nth_middle in NB.
      pose proof MCc as [[_ BA] _]. cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA.
      pose proof (u8ro_read psegsS mc pmode cur (Z.of_nat (length s)) _ (wa (pmode + Z.of_nat (length s))) BA
                    ltac:(rewrite Nat2Z.id; exact NB) ltac:(lia) eq_refl) as RD.
      rewrite firstn_all in RCc.
       
      zstep. zstep. zstep. zstep. try rewrite (unsigned_lit8 0) by lia.
      repeat zb.    
      eapply K; [exact MCc| exact RCc| exact MUc| exact WMc| exact MIc].
    -  
      assert (IL : (i < length s)%nat) by lia.
      pose proof (mode_byte s cur i PRE ltac:(lia)) as NB.
      rewrite app_nth1 in NB by lia.
      pose proof (proj1 (Forall_nth (fun c => 0 < c < 256) s) SB i 0 IL) as CR. cbn beta in CR.
      pose proof MCc as [[_ BA] _]. cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA.
      pose proof (u8ro_read psegsS mc pmode cur (Z.of_nat i) _ (wa (pmode + Z.of_nat i)) BA
                    ltac:(rewrite Nat2Z.id; exact NB) ltac:(lia) eq_refl) as RD.
      assert (RWS : ZArmsD.gz_rw (firstn (S i) s) = gz_step (ZArmsD.gz_rw (firstn i s)) (nth i s 0))
        by (rewrite (firstn_S_snoc s i 0 IL), gz_rw_snoc; reflexivity).
      set (ch := nth i s 0) in *. clearbody ch.
      assert (IHa : forall (mc' : word -> option byte) (x17' : word), rw_cells psegsS mc' pmode [CB 8 cur] ->
                 rw_cells psegsS mc' prw [C4 (Z_to_bv 64 (gz_step (ZArmsD.gz_rw (firstn i s)) ch))] ->
                 munch [(prw, prw + 4)] m mc' -> wmono psegsS m mc' -> mem_inv psegsS mc' ->
                 evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (Z.of_nat i + 1)) (Z_to_bv 64 pmode) (Z_to_bv 64 prw)
                                      (Z_to_bv 64 113) (Z_to_bv 64 97) (Z_to_bv 64 114) (Z_to_bv 64 119) x17' x18 x19 x20 x21 x22 x23
                                      x24 x25 x26 x27 x28 x29 x30 x31)
                                 F (Z_to_bv 64 (addr! (AddrPS.f_build_mode + 0x16c))) fc None mc' (seg_rom psegsS))).
      { intros mc' x17' MC' RC' MU' WM' MI'. replace (Z.of_nat i + 1) with (Z.of_nat (S i)) by lia.
        apply (IH (S i) mc' x17'); [lia| lia| exact MC'| rewrite RWS; exact RC'| exact MU'| exact WM'| exact MI']. }
       
      zstep. zstep. zstep. zstep. cbn beta. rewrite (unsigned_lit8 ch) by lia. zstep. rewrite (lts_small 113 ch) by lia.
      destruct (Z.ltb_spec 113 ch) as [GT|LE].
      +  
        br_f B1. clear B1. zstep.
        destruct (Z.eq_dec ch 114) as [R|NR].
        *  
          br_t B2. clear B2. zstep. zstep. zstep. zstep.
          apply IHa; try assumption. unfold gz_step. rewrite R. cbn. assumption.
        *  
          br_f B2. clear B2. zstep.
          destruct (Z.eq_dec ch 119) as [W|NW].
          --  
             br_t B3. clear B3. zstep. zstep. zstep. zstep. zstep.
             apply IHa; try assumption. unfold gz_step. rewrite W. cbn. assumption.
          --  
             br_f B3. clear B3. zstep. zstep. zstep.
             apply IHa; try assumption. unfold gz_step.
             rewrite (proj2 (Z.eqb_neq ch 114) NR), (proj2 (Z.eqb_neq ch 119) NW), (proj2 (Z.eqb_neq ch 97) ltac:(lia)). cbn. assumption.
      +  
        br_t B1. clear B1. zstep.
        destruct (Z.eq_dec ch 97) as [A|NA].
        *  
          br_f B2. clear B2. zstep. zstep. zstep. zstep. zstep.
          apply IHa; try assumption. unfold gz_step. rewrite A. cbn. assumption.
        *  
          br_t B2. clear B2. zstep. br_t B3. clear B3. zstep. zstep.
          apply IHa; try assumption. unfold gz_step.
          rewrite (proj2 (Z.eqb_neq ch 114) ltac:(lia)), (proj2 (Z.eqb_neq ch 119) ltac:(lia)), (proj2 (Z.eqb_neq ch 97) NA). cbn. assumption. }
  intros i x17 Ei RCi. eapply MAIN; [reflexivity| exact Ei| exact MC| exact RCi| apply munch_refl| apply wmono_refl| exact MI].
Qed.

 
 
 
Lemma bm_tail : forall (Q : machine_state -> Prop) (s : list Z) (cur : list byte) (pmode prw : Z) (w0 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsS m pmode [CB 8 cur] -> length cur = 8%nat -> firstn (length s) cur = Stdio.to_bytes s ->
  (length s <= 7)%nat -> Forall (fun c => 0 < c < 256) s -> rw_cells psegsS m prw [C4 w0] -> mem_inv psegsS m ->
  (pmode + 8 <= prw \/ prw + 4 <= pmode) ->
  (forall (m' : word -> option byte) (cur' : list byte) (y10 y17 : word),
     rw_cells psegsS m' pmode [CB 8 cur'] -> length cur' = 8%nat -> firstn (S (length s)) cur' = Stdio.to_bytes (s ++ [0]) ->
     rw_cells psegsS m' prw [C4 (Z_to_bv 64 (ZArmsD.gz_rw s))] ->
     munch [(pmode, pmode + 8); (prw, prw + 4)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 (Z_to_bv 64 pmode) (Z_to_bv 64 prw) (Z_to_bv 64 113) (Z_to_bv 64 97)
                          (Z_to_bv 64 114) (Z_to_bv 64 119) y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (ret_pc x1) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 pmode) (Z_to_bv 64 prw) (Z_to_bv 64 (Z.of_nat (length s)))
                       x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrPS.f_build_mode + 0x14c))) fc None m (seg_rom psegsS)).
Proof.
  intros Q s cur pmode prw w0 m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    MC CL PRE SL SB RC MI D K.
  pose proof (rw_cells_bound psegsS m pmode [CB 8 cur] MC) as MB. cbn [cells_size csize] in MB.
  pose proof (munch_refl [(pmode, pmode + 8); (prw, prw + 4)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  destruct (cb8_split m pmode cur (length s) CL ltac:(lia) MC) as (P1 & P2 & P3). clear MC.
  pose proof (munch_refl [(pmode + Z.of_nat (length s), pmode + Z.of_nat (length s) + 1)] m) as MU1.
  pose proof (conj P1 P3) as KEEP. clear P1 P3.
  

  zstep. zstep.
  remember (pmode + Z.of_nat (length s)) as eK eqn:EK in *.
  zstep. zstep. zstep. zstep.
  subst eK.
  destruct KEEP as (P1 & P3).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    assert (P1' : rw_cells psegsS mx pmode [CB (length s) (firstn (length s) cur)])
      by (eapply rw_cells_transport; [exact P1| exact MU1| eassumption| cbn; lia]);
    assert (P3' : rw_cells psegsS mx (pmode + Z.of_nat (length s) + 1) [CB (7 - length s) (skipn (S (length s)) cur)])
      by (eapply rw_cells_transport; [exact P3| exact MU1| eassumption| cbn; lia]) end.
  clear P1 P3 MU1.
  lazymatch goal with H : rw_cells psegsS ?mx (pmode + Z.of_nat (length s)) [C1 (Z_to_bv 8 0)] |- _ =>
    pose proof (cb8_merge mx pmode (firstn (length s) cur) (skipn (S (length s)) cur) (Z_to_bv 8 0) (length s) (7 - length s)
                  ltac:(rewrite length_firstn; lia) ltac:(rewrite length_skipn; lia) ltac:(lia) P1' H P3') as MC'; clear H P1' P3' end.
  set (cur' := firstn (length s) cur ++ Z_to_bv 8 0 :: skipn (S (length s)) cur) in *.
  assert (CL' : length cur' = 8%nat) by (subst cur'; rewrite length_app, length_firstn; cbn; rewrite length_skipn; lia).
  assert (PRE' : firstn (S (length s)) cur' = Stdio.to_bytes (s ++ [0])).
  { subst cur'. rewrite (firstn_app (S (length s))), length_firstn, PRE.
    replace (S (length s) - Nat.min (length s) (length cur))%nat with 1%nat by lia.
    rewrite firstn_all2 by (unfold Stdio.to_bytes; rewrite length_map; lia). cbn [firstn].
    unfold Stdio.to_bytes. rewrite map_app. reflexivity. }
  clearbody cur'.
   
  zstep. zstep.
  change (Z_to_bv 64 0) with (Z_to_bv 64 (Z.of_nat 0)).
  eapply (bm_scan Q s cur' pmode prw _ F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31);
    [eassumption| exact CL'| exact PRE'| exact SL| exact SB| eassumption| exact D| | lia| ].
  - intros m' y10 y17 MC2 RC2 MU2 WM2 MI2. eapply K; [exact MC2| exact CL'| exact PRE'| exact RC2| | | exact MI2].
    + eapply munch_trans; [eassumption|]. eapply munch_weaken; [| exact MU2]. intros x; cbn; tauto.
    + eapply wmono_trans; eassumption.
  - lazymatch goal with H : rw_cells psegsS _ prw [C4 ?w] |- _ =>
      assert (EW : w = Z_to_bv 64 (ZArmsD.gz_rw (firstn 0 s))) by (vm_compute; reflexivity); rewrite EW in H; exact H end.
Qed.

 
 
 
 
Local Lemma extra_bytes : forall m, mem_inv psegsS m -> bytes_at psegsS m AddrPS.d_build_mode__extra (map (Z_to_bv 8) ZArmsD.GZ_EXTRA).
Proof.
  intros m MI. apply (ro_bytes_at psegsS); [exact MI| lia| rewrite length_map; unfold ZArmsD.GZ_EXTRA; cbn [length]; lia| ].
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.

Local Lemma extra_nth : forall c, 0 <= c < 21 ->
  nth_error (map (Z_to_bv 8) ZArmsD.GZ_EXTRA) (Z.to_nat c) = Some (Z_to_bv 8 (Prelim.znth ZArmsD.GZ_EXTRA c)).
Proof.
  intros c Hc. rewrite nth_error_map. unfold Prelim.znth. replace (c <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  rewrite (nth_error_nth' ZArmsD.GZ_EXTRA 0); [reflexivity|]. unfold ZArmsD.GZ_EXTRA; cbn [length]; lia.
Qed.

Local Lemma extra_range : forall c, 0 <= c < 21 -> 0 < Prelim.znth ZArmsD.GZ_EXTRA c < 256.
Proof.
  intros c Hc. assert (E : exists k : nat, (k < 21)%nat /\ c = Z.of_nat k) by (exists (Z.to_nat c); lia).
  destruct E as (k & Hk & ->). do 21 (destruct k as [|k]; [vm_compute; split; reflexivity|]). lia.
Qed.



Lemma bm_body : forall (Q : machine_state -> Prop) (j : nat) (cur : list byte) (pcj : Z)
    (vA pmode prw : Z) (v : vmc) (payload : list byte) (w : word) (m0 m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x6 x7 x8 x9 x13 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA (set_pc v pcj) -> u8ro psegsS m (mv_prog v) payload -> mem_inv psegsS m -> opnd_pre vA v payload ->
  mv_pc v <= pcj <= mv_frame_end v ->
  rw_cells psegsS m pmode [CB 8 cur] -> length cur = 8%nat -> rw_cells psegsS m prw [C4 w] ->
  (pmode + 8 <= vA \/ vA + VSIZE <= pmode) -> (prw + 4 <= vA \/ vA + VSIZE <= prw) -> (pmode + 8 <= prw \/ prw + 4 <= pmode) ->
  (pmode + 8 <= mv_prog v \/ mv_prog v + mv_prog_len v <= pmode) -> (prw + 4 <= mv_prog v \/ mv_prog v + mv_prog_len v <= prw) ->
  munch [(vA + 16, vA + 24); (pmode, pmode + 8); (prw, prw + 4)] m0 m -> wmono psegsS m0 m -> (j < 7)%nat ->
  (forall (m' : word -> option byte) (y6 y7 y28 : word),
     VAT psegsS m' vA (set_pc v (snd (obyte (mv_frame_end v) payload pcj))) -> u8ro psegsS m' (mv_prog v) payload -> mem_inv psegsS m' ->
     rw_cells psegsS m' pmode
       [CB 8 (firstn j cur ++ Z_to_bv 8 (Prelim.znth ZArmsD.GZ_EXTRA (fst (obyte (mv_frame_end v) payload pcj) mod 21)) :: skipn (S j) cur)] ->
     rw_cells psegsS m' prw [C4 w] -> munch [(vA + 16, vA + 24); (pmode, pmode + 8); (prw, prw + 4)] m0 m' -> wmono psegsS m0 m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 AddrPS.d_build_mode__extra) y6 y7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 pmode) (Z_to_bv 64 prw)
                          x13 (Z_to_bv 64 (pmode + Z.of_nat j + 1)) (Z_to_bv 64 135) (Z_to_bv 64 21) x17
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrPS.f_build_mode + 0x124))) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 AddrPS.d_build_mode__extra) x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 pmode) (Z_to_bv 64 prw)
                       x13 (Z_to_bv 64 (pmode + Z.of_nat j)) (Z_to_bv 64 135) (Z_to_bv 64 21) x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrPS.f_build_mode + 0xc0))) fc None m (seg_rom psegsS)).
Proof.
  intros Q j cur pcj vA pmode prw v payload w m0 m F fc x1 x2 x3 x4 x6 x7 x8 x9 x13 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    x28 x29 x30 x31 V PB MI (WF & VP & VB & PL & LE & FE & PP & SEP) PCR MC CL RC D1 D2 D3 D4 D5 MU WM J7 K.
  unfold VSIZE in *.
  pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg. pose proof (wf_frame_end v WF) as Rfe.
  pose proof (wf_pc v WF) as Rpc. unfold zu64 in Rpl, Rpg, Rfe, Rpc.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (rw_cells_bound psegsS m pmode [CB 8 cur] MC) as MB. cbn [cells_size csize] in MB.
   
  assert (JOIN : forall (mj : word -> option byte) (c pc1 : Z) (y7 y28 : word),
            c = fst (obyte (mv_frame_end v) payload pcj) mod 21 -> pc1 = snd (obyte (mv_frame_end v) payload pcj) ->
            VAT psegsS mj vA (set_pc v pc1) -> u8ro psegsS mj (mv_prog v) payload -> mem_inv psegsS mj ->
            rw_cells psegsS mj pmode [CB 8 cur] -> rw_cells psegsS mj prw [C4 w] ->
            munch [(vA + 16, vA + 24); (pmode, pmode + 8); (prw, prw + 4)] m0 mj -> wmono psegsS m0 mj ->
            evt psegsS Q (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 AddrPS.d_build_mode__extra) (Z_to_bv 64 c) y7 x8 x9 (Z_to_bv 64 vA)
                                 (Z_to_bv 64 pmode) (Z_to_bv 64 prw) x13 (Z_to_bv 64 (pmode + Z.of_nat j)) (Z_to_bv 64 135) (Z_to_bv 64 21) x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 x29 x30 x31)
                            F (Z_to_bv 64 (addr! (AddrPS.f_build_mode + 0x114))) fc None mj (seg_rom psegsS))).
  { intros mj c pc1 y7 y28 Ec Epc Vj PBj MIj MCj RCj MUj WMj.
    assert (Hc : 0 <= c < 21) by (rewrite Ec; apply Z.mod_pos_bound; lia).
    pose proof (u8ro_read psegsS mj AddrPS.d_build_mode__extra (map (Z_to_bv 8) ZArmsD.GZ_EXTRA) c _
                  (wa (AddrPS.d_build_mode__extra + c)) (extra_bytes mj MIj) (extra_nth c Hc) ltac:(lia) eq_refl) as RDX.
    pose proof (extra_range c Hc) as XR.
     
    zstep. zstep. cbn beta. rewrite (unsigned_lit8 (Prelim.znth ZArmsD.GZ_EXTRA c)) by lia.
     
    destruct (cb8_split mj pmode cur j CL ltac:(lia) MCj) as (P1 & P2 & P3). clear MCj.
    pose proof (munch_refl [(pmode + Z.of_nat j, pmode + Z.of_nat j + 1)] mj) as MU1.
    pose proof (conj P1 P3) as KEEP. clear P1 P3.
    remember (pmode + Z.of_nat j) as eJ eqn:EJ in *.
    zstep.
    subst eJ.
     
    assert (EL : le1 (Z_to_bv 64 (Prelim.znth ZArmsD.GZ_EXTRA c)) = cbytes (C1 (Z_to_bv 8 (Prelim.znth ZArmsD.GZ_EXTRA c))))
      by (unfold le1; cbn [Z_to_le_bytes cbytes]; rewrite unsigned_lit by lia; reflexivity).
    rewrite EL.
    pose proof (rw_cells_store_ok psegsS mj (pmode + Z.of_nat j) [CB 1 [nth j cur (Z_to_bv 8 0)]] 0 _ 1 P2 eq_refl eq_refl) as SOK.
    pose proof (rw_cells_write psegsS mj (pmode + Z.of_nat j) [CB 1 [nth j cur (Z_to_bv 8 0)]] 0 _
                  (C1 (Z_to_bv 8 (Prelim.znth ZArmsD.GZ_EXTRA c))) P2 eq_refl eq_refl I) as P2'.
    cbn [cell_upd Nat.eqb] in P2'. clear P2.
    destruct KEEP as (P1 & P3).
     
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (MU1' : munch [(pmode + Z.of_nat j, pmode + Z.of_nat j + 1)] mj mx)
        by (apply munch_write; [exact MU1| lia| cbn; lia| cbn; lia]);
      assert (WM1' : wmono psegsS mj mx) by (apply wmono_write; apply wmono_refl);
      assert (P1' : rw_cells psegsS mx pmode [CB j (firstn j cur)])
        by (eapply rw_cells_transport; [exact P1| exact MU1'| exact WM1'| cbn; lia]);
      assert (P3' : rw_cells psegsS mx (pmode + Z.of_nat j + 1) [CB (7 - j) (skipn (S j) cur)])
        by (eapply rw_cells_transport; [exact P3| exact MU1'| exact WM1'| cbn; lia]);
      assert (Vj' : VAT psegsS mx vA (set_pc v pc1))
        by (unfold VAT in *; eapply rw_cells_transport; [exact Vj| exact MU1'| exact WM1'| rewrite vcells_size; unfold VSIZE; cbn; lia]);
      assert (PBj' : u8ro psegsS mx (mv_prog v) payload)
        by (unfold u8ro in *; eapply bytes_at_transport; [exact PBj| exact MU1'| cbn; lia]);
      assert (RCj' : rw_cells psegsS mx prw [C4 w]) by (eapply rw_cells_transport; [exact RCj| exact MU1'| exact WM1'| cbn; lia]);
      assert (MIj' : mem_inv psegsS mx) by (apply mem_inv_store; [exact MIj| exact SOK]);
      assert (MUj' : munch [(vA + 16, vA + 24); (pmode, pmode + 8); (prw, prw + 4)] m0 mx)
        by (apply munch_write; [exact MUj| lia| cbn; lia| cbn; lia]);
      assert (WMj' : wmono psegsS m0 mx) by (apply wmono_write; exact WMj);
      pose proof (cb8_merge mx pmode (firstn j cur) (skipn (S j) cur) _ j (7 - j)
                    ltac:(rewrite length_firstn; lia) ltac:(rewrite length_skipn; lia) ltac:(lia) P1' P2' P3') as MC' end.
    clear P1 P3 MU1 MU1' WM1' P1' P2' P3' Vj PBj RCj MIj MUj WMj SOK.
     
    zstep.
    subst c pc1.
    eapply K; eassumption. }
  vat_open V.
   
  zstep. zstep. zstep.
  destruct (Z.ltb_spec pcj (mv_frame_end v)) as [LT|GE].
  -  
    br_f B1. clear B1.
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in payload pcj ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
    pose proof (u8ro_read psegsS _ (mv_prog v) payload pcj b0 (wa (mv_prog v + pcj)) PB NB0 ltac:(lia) eq_refl) as RD0.
    zstep. cbn beta. pose proof (bv_unsigned_in_range 8 b0) as RB0. unfold bv_modulus in RB0. cbn in RB0. change (2 ^ 8) with 256 in RB0.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- context [Z.shiftr ?e 60] => fold_byte b0 RB0 (Z.shiftr e 60) (bv_unsigned b0 / 21) end.
     
    zstep. zstep. zstep.
    lazymatch goal with |- context [Z.land ?e 255] => fold_byte b0 RB0 (Z.land e 255) (bv_unsigned b0 mod 21) end.
    zstep.
    eapply (JOIN _ (bv_unsigned b0 mod 21) (pcj + 1)).
    + unfold obyte. rewrite (proj2 (Z.ltb_lt _ _) LT). cbn [fst]. rewrite ZB0. reflexivity.
    + unfold obyte. rewrite (proj2 (Z.ltb_lt _ _) LT). reflexivity.
    + vat_close. eassumption.
    + eassumption.
    + eassumption.
    + eassumption.
    + eassumption.
    + eassumption.
    + eassumption.
  -  
    br_t B1. clear B1.
    zstep.
    change (Z_to_bv 64 0) with (Z_to_bv 64 (0 mod 21)).
    eapply (JOIN _ (0 mod 21) pcj).
    + unfold obyte. rewrite (proj2 (Z.ltb_ge _ _) GE). reflexivity.
    + unfold obyte. rewrite (proj2 (Z.ltb_ge _ _) GE). reflexivity.
    + vat_close. eassumption.
    + eassumption.
    + eassumption.
    + eassumption.
    + eassumption.
    + eassumption.
    + eassumption.
Qed.

 
Local Lemma cur_step : forall (cur : list byte) (j k : nat) (b : byte), length cur = 8%nat -> (j < 8)%nat ->
  firstn (S j) (firstn j cur ++ b :: skipn (S j) cur) = firstn j cur ++ [b]
  /\ skipn (S j + k) (firstn j cur ++ b :: skipn (S j) cur) = skipn (S j + k) cur
  /\ length (firstn j cur ++ b :: skipn (S j) cur) = 8%nat.
Proof.
  intros cur j k b L J. assert (LF : length (firstn j cur) = j) by (rewrite length_firstn; lia).
  split; [| split].
  - rewrite firstn_app, LF, firstn_all2 by lia. replace (S j - j)%nat with 1%nat by lia. reflexivity.
  - rewrite skipn_app, LF, skipn_all2 by lia. replace (S j + k - j)%nat with (S k) by lia. cbn [app skipn].
    rewrite skipn_skipn. f_equal. lia.
  - rewrite length_app, LF. cbn [length]. rewrite length_skipn. lia.
Qed.

Local Lemma bm_extras_S : forall fe payload pc k, bm_extras fe payload pc (S k) =
  let '(c, pc1) := obyte fe payload pc in let '(rest, pc2) := bm_extras fe payload pc1 k in
  (Prelim.znth ZArmsD.GZ_EXTRA (c mod 21) :: rest, pc2).
Proof. reflexivity. Qed.

 
Lemma bm_loop : forall (Q : machine_state -> Prop) (r j : nat) (cur : list byte) (pcj : Z)
    (vA pmode prw : Z) (v : vmc) (payload : list byte) (w : word) (m0 m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA (set_pc v pcj) -> u8ro psegsS m (mv_prog v) payload -> mem_inv psegsS m -> opnd_pre vA v payload ->
  mv_pc v <= pcj <= mv_frame_end v ->
  rw_cells psegsS m pmode [CB 8 cur] -> length cur = 8%nat -> rw_cells psegsS m prw [C4 w] ->
  (pmode + 8 <= vA \/ vA + VSIZE <= pmode) -> (prw + 4 <= vA \/ vA + VSIZE <= prw) -> (pmode + 8 <= prw \/ prw + 4 <= pmode) ->
  (pmode + 8 <= mv_prog v \/ mv_prog v + mv_prog_len v <= pmode) -> (prw + 4 <= mv_prog v \/ mv_prog v + mv_prog_len v <= prw) ->
  munch [(vA + 16, vA + 24); (pmode, pmode + 8); (prw, prw + 4)] m0 m -> wmono psegsS m0 m -> (j + S r <= 7)%nat ->
  (forall (m' : word -> option byte) (y5 y6 y7 y14 y15 y16 y17 y28 : word),
     VAT psegsS m' vA (set_pc v (snd (bm_extras (mv_frame_end v) payload pcj (S r)))) -> u8ro psegsS m' (mv_prog v) payload ->
     mem_inv psegsS m' ->
     rw_cells psegsS m' pmode
       [CB 8 (firstn j cur ++ Stdio.to_bytes (fst (bm_extras (mv_frame_end v) payload pcj (S r))) ++ skipn (j + S r) cur)] ->
     rw_cells psegsS m' prw [C4 w] -> munch [(vA + 16, vA + 24); (pmode, pmode + 8); (prw, prw + 4)] m0 m' -> wmono psegsS m0 m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 pmode) (Z_to_bv 64 prw) (Z_to_bv 64 (Z.of_nat (j + S r)))
                          y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrPS.f_build_mode + 0x14c))) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 AddrPS.d_build_mode__extra) x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 pmode) (Z_to_bv 64 prw)
                       (Z_to_bv 64 (Z.of_nat (j + S r))) (Z_to_bv 64 (pmode + Z.of_nat j)) (Z_to_bv 64 135) (Z_to_bv 64 21)
                       (Z_to_bv 64 (pmode + Z.of_nat (j + S r))) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrPS.f_build_mode + 0xc0))) fc None m (seg_rom psegsS)).
Proof.
  intros Q r. induction r as [|r IH];
    intros j cur pcj vA pmode prw v payload w m0 m F fc x1 x2 x3 x4 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
      V PB MI OP PCR MC CL RC D1 D2 D3 D4 D5 MU WM JR K;
    pose proof OP as (WF & VP & VB & PL & LE & FE & PP & SEP); unfold VSIZE in *;
    pose proof (rw_cells_bound psegsS m pmode [CB 8 cur] MC) as MB; cbn [cells_size csize] in MB;
    pose proof (obyte_range (mv_frame_end v) payload pcj ltac:(lia)) as [OR1 OR2];
    destruct (obyte (mv_frame_end v) payload pcj) as [c1 pc1] eqn:EO; cbn [fst snd] in OR1, OR2.
  -  
    eapply (bm_body Q j cur pcj vA pmode prw v payload w m0 m F fc); try eassumption; [lia|].
    rewrite EO. cbn [fst snd]. intros m1 y6 y7 y28 V1 PB1 MI1 MC1 RC1 MU1 WM1.
    zstep. br_f B. clear B. zstep.
    eapply K; try eassumption.
    + cbn [bm_extras]. rewrite EO. exact V1.
    + cbn [bm_extras]. rewrite EO. cbn [fst Stdio.to_bytes map app]. rewrite Nat.add_1_r. exact MC1.
  -  
    destruct (cur_step cur j (S r) (Z_to_bv 8 (Prelim.znth ZArmsD.GZ_EXTRA (c1 mod 21))) CL ltac:(lia)) as (CS1 & CS2 & CS3).
    eapply (bm_body Q j cur pcj vA pmode prw v payload w m0 m F fc); try eassumption; [lia|].
    rewrite EO. cbn [fst snd]. intros m1 y6 y7 y28 V1 PB1 MI1 MC1 RC1 MU1 WM1.
    zstep. br_t B. clear B.
    replace (pmode + Z.of_nat j + 1) with (pmode + Z.of_nat (S j)) by lia.
    replace (j + S (S r))%nat with (S j + S r)%nat by lia.
    eapply (IH (S j) _ pc1 vA pmode prw v payload w m0 m1 F fc); try eassumption; [lia| lia| ].
    intros m' y5 y6' y7' y14 y15 y16 y17 y28' V' PB' MI' MC' RC' MU' WM'.
    replace (S j + S r)%nat with (j + S (S r))%nat by lia.
    eapply K; try eassumption.
    + rewrite bm_extras_S, EO. destruct (bm_extras (mv_frame_end v) payload pc1 (S r)) as [rest pc2]. cbn [fst snd] in V' |- *. exact V'.
    + rewrite bm_extras_S, EO.
      destruct (bm_extras (mv_frame_end v) payload pc1 (S r)) as [rest pc2] eqn:EB. cbn [fst] in MC' |- *.
      rewrite CS1, CS2 in MC'. replace (j + S (S r))%nat with (S j + S r)%nat by lia.
      cbn [Stdio.to_bytes map]. rewrite <- app_assoc in MC'. exact MC'.
Qed.

 
 
 
Local Lemma base_bytes : forall m, mem_inv psegsS m -> bytes_at psegsS m AddrPS.d_build_mode__base (map (Z_to_bv 8) ZArmsD.GZ_BASE).
Proof.
  intros m MI. apply (ro_bytes_at psegsS); [exact MI| lia| rewrite length_map; unfold ZArmsD.GZ_BASE; cbn [length]; lia| ].
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.

Local Lemma base_nth : forall c, 0 <= c < 5 ->
  nth_error (map (Z_to_bv 8) ZArmsD.GZ_BASE) (Z.to_nat c) = Some (Z_to_bv 8 (Prelim.znth ZArmsD.GZ_BASE c)).
Proof.
  intros c Hc. rewrite nth_error_map. unfold Prelim.znth. replace (c <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  rewrite (nth_error_nth' ZArmsD.GZ_BASE 0); [reflexivity|]. unfold ZArmsD.GZ_BASE; cbn [length]; lia.
Qed.

Local Lemma base_range : forall c, 0 <= c < 5 -> c <> 3 -> 0 < Prelim.znth ZArmsD.GZ_BASE c < 256.
Proof.
  intros c Hc N3. assert (E : exists k : nat, (k < 5)%nat /\ c = Z.of_nat k) by (exists (Z.to_nat c); lia).
  destruct E as (k & Hk & ->). do 5 (destruct k as [|k]; [first [vm_compute; split; reflexivity | exfalso; apply N3; reflexivity]|]). lia.
Qed.

Local Lemma bm_extras_props : forall fe payload k pc, pc <= fe ->
  length (fst (bm_extras fe payload pc k)) = k /\ Forall (fun c => 0 < c < 256) (fst (bm_extras fe payload pc k))
  /\ pc <= snd (bm_extras fe payload pc k) <= fe.
Proof.
  intros fe payload k. induction k as [|k IH]; intros pc H; [cbn; repeat split; [constructor| lia| lia]|].
  rewrite bm_extras_S. pose proof (obyte_range fe payload pc H) as [R1 R2].
  destruct (obyte fe payload pc) as [c pc1]. cbn [fst snd] in R1, R2.
  destruct (IH pc1 ltac:(lia)) as (L & A & R). destruct (bm_extras fe payload pc1 k) as [rest pc2]. cbn [fst snd] in *.
  split; [cbn; lia|]. split; [constructor; [apply extra_range; apply Z.mod_pos_bound; lia| exact A]| lia].
Qed.

Local Lemma bytes_at_firstn : forall m A bs n, bytes_at psegsS m A bs -> bytes_at psegsS m A (firstn n bs).
Proof.
  intros m A bs n (H1 & H2 & H3). split; [lia|]. rewrite length_firstn. split; [lia|].
  intros i Hi. rewrite nth_error_firstn' by lia. apply H3. lia.
Qed.

 
Lemma bm_finish : forall (vA pmode prw : Z) (v : vmc) (payload : list byte) (m0 mt m' : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (s : list Z) (pc3 : Z) (cur' : list byte)
    (x1 x2 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 x30 x31 y5 y6 y7 y10 y17 y28 : word),
  build_mode_fun (mv_frame_end v) payload (mv_pc v) = (s, ZArmsD.gz_rw s, pc3) ->
  VAT psegsS mt vA (set_pc v pc3) -> u8ro psegsS mt (mv_prog v) payload ->
  munch [(vA + 16, vA + 24); (pmode, pmode + 8); (prw, prw + 4)] m0 mt -> wmono psegsS m0 mt ->
  rw_cells psegsS m' pmode [CB 8 cur'] -> firstn (S (length s)) cur' = Stdio.to_bytes (s ++ [0]) ->
  rw_cells psegsS m' prw [C4 (Z_to_bv 64 (ZArmsD.gz_rw s))] ->
  munch [(pmode, pmode + 8); (prw, prw + 4)] mt m' -> wmono psegsS mt m' -> mem_inv psegsS m' ->
  (pmode + 8 <= vA \/ vA + VSIZE <= pmode) -> (prw + 4 <= vA \/ vA + VSIZE <= prw) ->
  (pmode + 8 <= mv_prog v \/ mv_prog v + mv_prog_len v <= pmode) -> (prw + 4 <= mv_prog v \/ mv_prog v + mv_prog_len v <= prw) ->
  Z.of_nat (length payload) = mv_prog_len v ->
  evt psegsS (P_build_mode_S_post x2 x3 x4 x8 x9 (Z_to_bv 64 pmode) (Z_to_bv 64 prw) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 x30 x31
                F fc x1 vA pmode prw v payload m0)
    (MS (mkR x1 x2 x3 x4 y5 y6 y7 x8 x9 y10 (Z_to_bv 64 pmode) (Z_to_bv 64 prw) (Z_to_bv 64 113) (Z_to_bv 64 97) (Z_to_bv 64 114)
             (Z_to_bv 64 119) y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegsS)).
Proof.
  intros vA pmode prw v payload m0 mt m' F fc s pc3 cur' x1 x2 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 x30 x31
    y5 y6 y7 y10 y17 y28 HB Vt PBt MUt WMt MC' PRE RC' MU' WM' MI' D1 D2 D4 D5 PL.
  unfold VSIZE in *.
  apply evt_done. unfold P_build_mode_S_post. rewrite HB.
  exists y5, y6, y7, y10, (Z_to_bv 64 113), (Z_to_bv 64 97), (Z_to_bv 64 114), (Z_to_bv 64 119), y17, y28, m'.
  cbv beta iota.
  split; [reflexivity|].
  split. { eapply munch_trans; [exact MUt|]. eapply munch_weaken; [| exact MU']. intros x; cbn; tauto. }
  split. { eapply wmono_trans; eassumption. }
  split; [exact MI'|].
  split. { unfold VAT in *. eapply rw_cells_transport; [exact Vt| exact MU'| exact WM'| rewrite vcells_size; unfold VSIZE; cbn; lia]. }
  split. { unfold u8ro in *. eapply bytes_at_transport; [exact PBt| exact MU'| cbn; lia]. }
  split; [| exact RC'].
  pose proof MC' as [[_ BA] _]. cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA.
  rewrite <- PRE. apply bytes_at_firstn. exact BA.
Qed.

 
Lemma bm_end : forall (vA pmode prw : Z) (v : vmc) (payload : list byte) (w : word) (m0 mt : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (s : list Z) (pc3 : Z) (cur : list byte)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  build_mode_fun (mv_frame_end v) payload (mv_pc v) = (s, ZArmsD.gz_rw s, pc3) ->
  (length s <= 7)%nat -> Forall (fun c => 0 < c < 256) s -> firstn (length s) cur = Stdio.to_bytes s -> length cur = 8%nat ->
  VAT psegsS mt vA (set_pc v pc3) -> u8ro psegsS mt (mv_prog v) payload -> mem_inv psegsS mt ->
  rw_cells psegsS mt pmode [CB 8 cur] -> rw_cells psegsS mt prw [C4 w] ->
  munch [(vA + 16, vA + 24); (pmode, pmode + 8); (prw, prw + 4)] m0 mt -> wmono psegsS m0 mt ->
  (pmode + 8 <= vA \/ vA + VSIZE <= pmode) -> (prw + 4 <= vA \/ vA + VSIZE <= prw) -> (pmode + 8 <= prw \/ prw + 4 <= pmode) ->
  (pmode + 8 <= mv_prog v \/ mv_prog v + mv_prog_len v <= pmode) -> (prw + 4 <= mv_prog v \/ mv_prog v + mv_prog_len v <= prw) ->
  Z.of_nat (length payload) = mv_prog_len v ->
  evt psegsS (P_build_mode_S_post x2 x3 x4 x8 x9 (Z_to_bv 64 pmode) (Z_to_bv 64 prw) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 x30 x31
                F fc x1 vA pmode prw v payload m0)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 pmode) (Z_to_bv 64 prw) (Z_to_bv 64 (Z.of_nat (length s))) x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 (addr! (AddrPS.f_build_mode + 0x14c))) fc None mt (seg_rom psegsS)).
Proof.
  intros vA pmode prw v payload w m0 mt F fc s pc3 cur x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
    x26 x27 x28 x29 x30 x31 HB SL SB PRE CL Vt PBt MIt MCt RCt MUt WMt D1 D2 D3 D4 D5 PL.
  eapply (bm_tail _ s cur pmode prw w mt F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
            x28 x29 x30 x31 MCt CL PRE SL SB RCt MIt D3).
  intros m' cur' y10 y17 MC' CL' PRE' RC' MU' WM' MI'.
  eapply bm_finish; [exact HB| exact Vt| exact PBt| exact MUt| exact WMt| exact MC'| exact PRE'| exact RC'| exact MU'| exact WM'| exact MI'
                    | exact D1| exact D2| exact D4| exact D5| exact PL].
Qed.

 
Local Definition bm_s (bsel : Z) (ex : list Z) : list Z :=
  (if Prelim.znth ZArmsD.GZ_BASE bsel =? 0 then [] else [Prelim.znth ZArmsD.GZ_BASE bsel]) ++ ex.

Lemma bm_phaseB : forall (bsel nxm pc2 vA pmode prw : Z) (v : vmc) (payload mb : list byte) (w0 : word) (m0 m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= bsel < 5 -> 0 <= nxm < 7 ->
  build_mode_fun (mv_frame_end v) payload (mv_pc v) =
    (bm_s bsel (fst (bm_extras (mv_frame_end v) payload pc2 (Z.to_nat nxm))),
     ZArmsD.gz_rw (bm_s bsel (fst (bm_extras (mv_frame_end v) payload pc2 (Z.to_nat nxm)))),
     snd (bm_extras (mv_frame_end v) payload pc2 (Z.to_nat nxm))) ->
  VAT psegsS m vA (set_pc v pc2) -> u8ro psegsS m (mv_prog v) payload -> mem_inv psegsS m -> opnd_pre vA v payload ->
  mv_pc v <= pc2 <= mv_frame_end v ->
  rw_cells psegsS m pmode [CB 8 mb] -> length mb = 8%nat -> rw_cells psegsS m prw [C4 w0] ->
  (pmode + 8 <= vA \/ vA + VSIZE <= pmode) -> (prw + 4 <= vA \/ vA + VSIZE <= prw) -> (pmode + 8 <= prw \/ prw + 4 <= pmode) ->
  (pmode + 8 <= mv_prog v \/ mv_prog v + mv_prog_len v <= pmode) -> (prw + 4 <= mv_prog v \/ mv_prog v + mv_prog_len v <= prw) ->
  munch [(vA + 16, vA + 24); (pmode, pmode + 8); (prw, prw + 4)] m0 m -> wmono psegsS m0 m ->
  evt psegsS (P_build_mode_S_post x2 x3 x4 x8 x9 (Z_to_bv 64 pmode) (Z_to_bv 64 prw) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 x30 x31
                F fc x1 vA pmode prw v payload m0)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 pmode) (Z_to_bv 64 prw) (Z_to_bv 64 bsel) (Z_to_bv 64 nxm) x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 (addr! (AddrPS.f_build_mode + 0x94))) fc None m (seg_rom psegsS)).
Proof.
  intros bsel nxm pc2 vA pmode prw v payload mb w0 m0 m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    x28 x29 x30 x31 BS NX HB V PB MI OP PCR MC CL RC D1 D2 D3 D4 D5 MU WM.
  pose proof OP as (WF & VP & VB & PL & LE & FE & PP & SEP). unfold VSIZE in *.
  pose proof (rw_cells_bound psegsS m pmode [CB 8 mb] MC) as MB. cbn [cells_size csize] in MB.
   
  zstep. zstep.
  destruct (Z.eq_dec bsel 3) as [B3|B3].
  -  
    br_f Bc. clear Bc.
    assert (E0 : bm_s bsel = fun ex => ex) by (subst bsel; reflexivity). rewrite E0 in HB. cbv beta in HB.
     
    zstep. zstep.
    destruct (Z.eq_dec nxm 0) as [N0|N0].
    +  
      br_t Bc. clear Bc. zstep.
      subst nxm. change (Z.to_nat 0) with 0%nat in HB. cbn [bm_extras fst snd] in HB.
      eapply (bm_end vA pmode prw v payload w0 m0 m F fc [] pc2 mb); try eassumption; [cbn; lia| constructor| reflexivity].
    +  
      br_f Bc. clear Bc.
      set (r := (Z.to_nat nxm - 1)%nat) in *. assert (NR : Z.to_nat nxm = S r) by (subst r; lia). rewrite NR in HB.
      destruct (bm_extras_props (mv_frame_end v) payload (S r) pc2 ltac:(lia)) as (LX & AX & RX).
      assert (KK : forall y13 y14 y17 : word, y13 = Z_to_bv 64 (Z.of_nat (0 + S r)) -> y14 = Z_to_bv 64 (pmode + Z.of_nat 0) ->
                y17 = Z_to_bv 64 (pmode + Z.of_nat (0 + S r)) -> forall y6 y7 y28 : word,
                evt psegsS (P_build_mode_S_post x2 x3 x4 x8 x9 (Z_to_bv 64 pmode) (Z_to_bv 64 prw) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                              x29 x30 x31 F fc x1 vA pmode prw v payload m0)
                  (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 AddrPS.d_build_mode__extra) y6 y7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 pmode) (Z_to_bv 64 prw)
                           y13 y14 (Z_to_bv 64 135) (Z_to_bv 64 21) y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 x29 x30 x31)
                      F (Z_to_bv 64 (addr! (AddrPS.f_build_mode + 0xc0))) fc None m (seg_rom psegsS))).
      { intros y13 y14 y17 -> -> -> y6 y7 y28.
        eapply (bm_loop _ r 0 mb pc2 vA pmode prw v payload w0 m0 m F fc); try eassumption; [cbn; lia|].
        intros m' y5 y6' y7' y14 y15 y16 y17' y28' V' PB' MI' MC' RC' MU' WM'.
        cbn [firstn app] in MC'.
        replace (Z.of_nat (0 + S r)) with (Z.of_nat (length (fst (bm_extras (mv_frame_end v) payload pc2 (S r))))) by (rewrite LX; reflexivity).
        assert (F1 : firstn (length (fst (bm_extras (mv_frame_end v) payload pc2 (S r))))
                       (Stdio.to_bytes (fst (bm_extras (mv_frame_end v) payload pc2 (S r))) ++ skipn (0 + S r) mb)
                     = Stdio.to_bytes (fst (bm_extras (mv_frame_end v) payload pc2 (S r)))).
        { rewrite firstn_app. unfold Stdio.to_bytes. rewrite length_map, firstn_all2, Nat.sub_diag by (rewrite length_map; lia).
          cbn [firstn]. rewrite app_nil_r. reflexivity. }
        assert (L1 : length (Stdio.to_bytes (fst (bm_extras (mv_frame_end v) payload pc2 (S r))) ++ skipn (0 + S r) mb) = 8%nat)
          by (rewrite length_app; unfold Stdio.to_bytes; rewrite length_map, length_skipn; lia).
        eapply (bm_end vA pmode prw v payload w0 m0 m' F fc _ _ _ x1 x2 x3 x4 y5 y6' y7' x8 x9 (Z_to_bv 64 vA) y14 y15 y16 y17' x18 x19 x20
                  x21 x22 x23 x24 x25 x26 x27 y28' x29 x30 x31 HB ltac:(lia) AX F1 L1 V' PB' MI' MC' RC' MU' WM' D1 D2 D3 D4 D5 PL). }
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply KK; [f_equal; lia| f_equal; lia| f_equal; lia].
  -  
    br_t Bc. clear Bc.
    assert (BR : 0 < Prelim.znth ZArmsD.GZ_BASE bsel < 256) by (apply base_range; lia).
    pose proof (u8ro_read psegsS m AddrPS.d_build_mode__base (map (Z_to_bv 8) ZArmsD.GZ_BASE) bsel _
                  (wa (AddrPS.d_build_mode__base + bsel)) (base_bytes m MI) (base_nth bsel BS) ltac:(lia) eq_refl) as RDB.
     
    zstep. zstep. zstep. zstep. cbn beta. rewrite (unsigned_lit8 (Prelim.znth ZArmsD.GZ_BASE bsel)) by lia.
    

    zstep.
    destruct (cb8_split m pmode mb 0 CL ltac:(lia) MC) as (P1 & P2 & P3). clear MC.
    assert (EL : le1 (Z_to_bv 64 (Prelim.znth ZArmsD.GZ_BASE bsel)) = cbytes (C1 (Z_to_bv 8 (Prelim.znth ZArmsD.GZ_BASE bsel))))
      by (unfold le1; cbn [Z_to_le_bytes cbytes]; rewrite unsigned_lit by lia; reflexivity).
    rewrite EL.
    pose proof (munch_refl [(pmode + Z.of_nat 0, pmode + Z.of_nat 0 + 1)] m) as MU1.
    

    replace (pmode + Z.of_nat 0) with pmode in P2 by lia.
    pose proof (rw_cells_store_ok psegsS m pmode [CB 1 [nth 0 mb (Z_to_bv 8 0)]] 0 _ 1 P2 eq_refl eq_refl) as SOK.
    pose proof (rw_cells_write psegsS m pmode [CB 1 [nth 0 mb (Z_to_bv 8 0)]] 0 _
                  (C1 (Z_to_bv 8 (Prelim.znth ZArmsD.GZ_BASE bsel))) P2 eq_refl eq_refl I) as P2'.
    cbn [cell_upd Nat.eqb] in P2'. clear P2.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (MU1' : munch [(pmode + Z.of_nat 0, pmode + Z.of_nat 0 + 1)] m mx)
        by (apply munch_write; [exact MU1| lia| cbn; lia| cbn; lia]);
      assert (WM1' : wmono psegsS m mx) by (apply wmono_write; apply wmono_refl);
      assert (P1' : rw_cells psegsS mx pmode [CB 0 (firstn 0 mb)])
        by (eapply rw_cells_transport; [exact P1| exact MU1'| exact WM1'| cbn; lia]);
      assert (P3' : rw_cells psegsS mx (pmode + Z.of_nat 0 + 1) [CB (7 - 0) (skipn 1 mb)])
        by (eapply rw_cells_transport; [exact P3| exact MU1'| exact WM1'| cbn; lia]);
      assert (V' : VAT psegsS mx vA (set_pc v pc2))
        by (unfold VAT in *; eapply rw_cells_transport; [exact V| exact MU1'| exact WM1'| rewrite vcells_size; unfold VSIZE; cbn; lia]);
      assert (PB' : u8ro psegsS mx (mv_prog v) payload)
        by (unfold u8ro in *; eapply bytes_at_transport; [exact PB| exact MU1'| cbn; lia]);
      assert (RC' : rw_cells psegsS mx prw [C4 w0]) by (eapply rw_cells_transport; [exact RC| exact MU1'| exact WM1'| cbn; lia]);
      assert (MI' : mem_inv psegsS mx) by (apply mem_inv_store; [exact MI| exact SOK]);
      assert (MU' : munch [(vA + 16, vA + 24); (pmode, pmode + 8); (prw, prw + 4)] m0 mx)
        by (apply munch_write; [exact MU| lia| cbn; lia| cbn; lia]);
      assert (WM' : wmono psegsS m0 mx) by (apply wmono_write; exact WM);
      assert (P2x : rw_cells psegsS mx (pmode + Z.of_nat 0) [C1 (Z_to_bv 8 (Prelim.znth ZArmsD.GZ_BASE bsel))])
        by (assert (G : forall a, a = pmode -> rw_cells psegsS mx a [C1 (Z_to_bv 8 (Prelim.znth ZArmsD.GZ_BASE bsel))])
              by (intros a ->; exact P2'); apply G; lia);
      pose proof (cb8_merge mx pmode (firstn 0 mb) (skipn 1 mb) _ 0 7
                    eq_refl ltac:(rewrite length_skipn; lia) ltac:(lia) P1' P2x P3') as MC';
      remember mx as m1 eqn:EM1 in * end.
    clear EM1 P1 P3 MU1 MU1' WM1' P1' P2' P2x P3' V PB RC MI MU WM SOK.
    cbn [firstn app] in MC'.
    assert (CL1 : length (Z_to_bv 8 (Prelim.znth ZArmsD.GZ_BASE bsel) :: skipn 1 mb) = 8%nat)
      by (cbn [length]; rewrite length_skipn; lia).
    unfold bm_s in HB. rewrite (proj2 (Z.eqb_neq (Prelim.znth ZArmsD.GZ_BASE bsel) 0) ltac:(lia)) in HB. cbn [app] in HB.
     
    zstep. zstep.
    destruct (Z.eq_dec nxm 0) as [N0|N0].
    +  
      br_f Bc. clear Bc. zstep.
      subst nxm. change (Z.to_nat 0) with 0%nat in HB. cbn [bm_extras fst snd] in HB.
      eapply (bm_end vA pmode prw v payload w0 m0 m1 F fc [Prelim.znth ZArmsD.GZ_BASE bsel] pc2
                (Z_to_bv 8 (Prelim.znth ZArmsD.GZ_BASE bsel) :: skipn 1 mb)); try eassumption;
        [cbn; lia| constructor; [lia| constructor]| reflexivity].
    +  
      br_t Bc. clear Bc.
      set (r := (Z.to_nat nxm - 1)%nat) in *. assert (NR : Z.to_nat nxm = S r) by (subst r; lia). rewrite NR in HB.
      destruct (bm_extras_props (mv_frame_end v) payload (S r) pc2 ltac:(lia)) as (LX & AX & RX).
      assert (KK : forall y13 y14 y17 : word, y13 = Z_to_bv 64 (Z.of_nat (1 + S r)) -> y14 = Z_to_bv 64 (pmode + Z.of_nat 1) ->
                y17 = Z_to_bv 64 (pmode + Z.of_nat (1 + S r)) -> forall y6 y7 y28 : word,
                evt psegsS (P_build_mode_S_post x2 x3 x4 x8 x9 (Z_to_bv 64 pmode) (Z_to_bv 64 prw) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                              x29 x30 x31 F fc x1 vA pmode prw v payload m0)
                  (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 AddrPS.d_build_mode__extra) y6 y7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 pmode) (Z_to_bv 64 prw)
                           y13 y14 (Z_to_bv 64 135) (Z_to_bv 64 21) y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 x29 x30 x31)
                      F (Z_to_bv 64 (addr! (AddrPS.f_build_mode + 0xc0))) fc None m1 (seg_rom psegsS))).
      { intros y13 y14 y17 -> -> -> y6 y7 y28.
        eapply (bm_loop _ r 1 (Z_to_bv 8 (Prelim.znth ZArmsD.GZ_BASE bsel) :: skipn 1 mb) pc2 vA pmode prw v payload w0 m0 m1 F fc);
          try eassumption; [lia|].
        intros m' y5 y6' y7' y14 y15 y16 y17' y28' V2 PB2 MI2 MC2 RC2 MU2 WM2.
        cbn [firstn app] in MC2.
        replace (Z.of_nat (1 + S r))
          with (Z.of_nat (length (Prelim.znth ZArmsD.GZ_BASE bsel :: fst (bm_extras (mv_frame_end v) payload pc2 (S r)))))
          by (cbn [length]; rewrite LX; reflexivity).
        assert (F1 : firstn (length (Prelim.znth ZArmsD.GZ_BASE bsel :: fst (bm_extras (mv_frame_end v) payload pc2 (S r))))
                       (Z_to_bv 8 (Prelim.znth ZArmsD.GZ_BASE bsel) :: Stdio.to_bytes (fst (bm_extras (mv_frame_end v) payload pc2 (S r)))
                          ++ skipn (1 + S r) (Z_to_bv 8 (Prelim.znth ZArmsD.GZ_BASE bsel) :: skipn 1 mb))
                     = Stdio.to_bytes (Prelim.znth ZArmsD.GZ_BASE bsel :: fst (bm_extras (mv_frame_end v) payload pc2 (S r)))).
        { cbn [length firstn]. unfold Stdio.to_bytes. cbn [map]. f_equal.
          rewrite firstn_app, length_map, firstn_all2, Nat.sub_diag by (rewrite length_map; lia).
          cbn [firstn]. rewrite app_nil_r. reflexivity. }
        assert (L1 : length (Z_to_bv 8 (Prelim.znth ZArmsD.GZ_BASE bsel) :: Stdio.to_bytes (fst (bm_extras (mv_frame_end v) payload pc2 (S r)))
                               ++ skipn (1 + S r) (Z_to_bv 8 (Prelim.znth ZArmsD.GZ_BASE bsel) :: skipn 1 mb)) = 8%nat).
        { cbn [length]. rewrite length_app. unfold Stdio.to_bytes. rewrite length_map, length_skipn. cbn [length].
          rewrite length_skipn. lia. }
        eapply (bm_end vA pmode prw v payload w0 m0 m' F fc _ _ _ x1 x2 x3 x4 y5 y6' y7' x8 x9 (Z_to_bv 64 vA) y14 y15 y16 y17' x18 x19 x20
                  x21 x22 x23 x24 x25 x26 x27 y28' x29 x30 x31 HB ltac:(cbn [length]; lia) ltac:(constructor; [exact BR| exact AX]) F1 L1
                  V2 PB2 MI2 MC2 RC2 MU2 WM2 D1 D2 D3 D4 D5 PL). }
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply KK; [f_equal; lia| f_equal; lia| f_equal; lia].
Qed.

 
 
 
Theorem P_build_mode_S : P_build_mode_S_stmt.
Proof.
  unfold P_build_mode_S_stmt.
  intros vA pmode prw v payload m F fc mb w0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    x28 x29 x30 x31 V PB MI OP CL MC RC D1 D2 D3 D4 D5.
  pose proof OP as (WF & VP & VB & PL & LE & FE & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
  pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24); (pmode, pmode + 8); (prw, prw + 4)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  vat_open V. unfold S_BUILD_MODE.
   
  zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  -  
    br_f K1. clear K1.
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
    pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v) b0 (wa (mv_prog v + mv_pc v)) PB NB0 ltac:(lia) eq_refl) as RD0.
    zstep. cbn beta. pose proof (bv_unsigned_in_range 8 b0) as RB0. unfold bv_modulus in RB0. cbn in RB0. change (2 ^ 8) with 256 in RB0.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- context [Z.land ?e 255] => fold_byte b0 RB0 (Z.land e 255) (bv_unsigned b0 mod 5) end.
    assert (O1 : obyte (mv_frame_end v) payload (mv_pc v) = (bv_unsigned b0, mv_pc v + 1))
      by (unfold obyte; rewrite (proj2 (Z.ltb_lt _ _) LT1), ZB0; reflexivity).
     
    zstep.
    destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [LT2|GE2].
    +  
      br_t K2. clear K2.
      zstep. zstep. zstep. zstep.
      destruct (nth_error_in payload (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
      pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v + 1) b1 (wa (mv_prog v + (mv_pc v + 1))) PB NB1 ltac:(lia) eq_refl) as RD1.
      zstep. cbn beta. pose proof (bv_unsigned_in_range 8 b1) as RB1. unfold bv_modulus in RB1. cbn in RB1. change (2 ^ 8) with 256 in RB1.
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      lazymatch goal with |- context [Z.shiftr ?e 2] => fold_byte b1 RB1 (Z.shiftr e 2) (bv_unsigned b1 / 7) end.
       
      zstep. zstep. zstep. zstep.
      lazymatch goal with |- context [Z.land ?e 255] => fold_byte b1 RB1 (Z.land e 255) (bv_unsigned b1 mod 7) end.
       
      assert (O2 : obyte (mv_frame_end v) payload (mv_pc v + 1) = (bv_unsigned b1, mv_pc v + 2))
        by (unfold obyte; rewrite (proj2 (Z.ltb_lt _ _) LT2), ZB1; f_equal; lia).
      eapply (bm_phaseB (bv_unsigned b0 mod 5) (bv_unsigned b1 mod 7) (mv_pc v + 2) vA pmode prw v payload mb w0 m);
        try eassumption; try (vat_close; eassumption); try lia.
       
      unfold build_mode_fun. rewrite O1. cbn beta iota. rewrite O2. cbn beta iota.
      destruct (bm_extras (mv_frame_end v) payload (mv_pc v + 2) (Z.to_nat (bv_unsigned b1 mod 7))) as [ex pc3].
      reflexivity.
    +  
      br_f K2. clear K2.
      zstep. zstep.
      assert (O2 : obyte (mv_frame_end v) payload (mv_pc v + 1) = (0, mv_pc v + 1))
        by (unfold obyte; rewrite (proj2 (Z.ltb_ge _ _) GE2); reflexivity).
      eapply (bm_phaseB (bv_unsigned b0 mod 5) 0 (mv_pc v + 1) vA pmode prw v payload mb w0 m);
        try eassumption; try (vat_close; eassumption); try lia.
      unfold build_mode_fun. rewrite O1. cbn beta iota. rewrite O2. cbn beta iota.
      reflexivity.
  -  
    br_t K1. clear K1.
    zstep. zstep.
    br_t K2. clear K2.
    zstep. zstep.
    assert (O1 : obyte (mv_frame_end v) payload (mv_pc v) = (0, mv_pc v))
      by (unfold obyte; rewrite (proj2 (Z.ltb_ge _ _) GE1); reflexivity).
    eapply (bm_phaseB 0 0 (mv_pc v) vA pmode prw v payload mb w0 m);
      try eassumption; try (vat_close; eassumption); try lia.
    unfold build_mode_fun. rewrite O1. cbn beta iota. rewrite O1. cbn beta iota.
    reflexivity.
Qed.
