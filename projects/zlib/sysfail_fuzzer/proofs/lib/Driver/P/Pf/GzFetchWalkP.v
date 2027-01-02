(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Ltac zs_idioms ::=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
#[local] Ltac zs_idioms_in H ::=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.
#[local] Abbreviation mem := (word -> option byte).

 
Lemma gf_mod64_s : forall x, -2^63 <= x < 2^63 -> x mod 2^64 = if x <? 0 then x + 2^64 else x.
Proof.
  intros x Hx. destruct (Z.ltb_spec x 0) as [Hn|Hn].
  - rewrite <- (Z.mod_add x 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. reflexivity.
Qed.
Lemma gf_eqb_s32 : forall e c, -2^31 <= e < 2^31 -> -2^31 <= c < 2^31 ->
  bv_eqb (Z_to_bv 64 e) (Z_to_bv 64 c) = (e =? c).
Proof.
  intros e c He Hc. unfold bv_eqb. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2 ^ 64). rewrite (gf_mod64_s e) by lia. rewrite (gf_mod64_s c) by lia.
  destruct (Z.eqb_spec e c) as [E|E].
  - subst c. apply Z.eqb_refl.
  - apply Z.eqb_neq. destruct (Z.ltb_spec e 0), (Z.ltb_spec c 0); lia.
Qed.

 
Local Ltac gf_eqb32 :=
  repeat match goal with
         | |- context [bv_eqb (Z_to_bv 64 ?e) (Z_to_bv 64 ?c)] => rewrite (gf_eqb_s32 e c) by lia
         end.
Local Ltac gf_fin K :=
  lazymatch type of K with
  | negb (Z.eqb _ _) = true => apply negb_true_iff in K; apply Z.eqb_neq in K
  | negb (Z.eqb _ _) = false => apply negb_false_iff in K; apply Z.eqb_eq in K
  | Z.eqb _ _ = true => apply Z.eqb_eq in K
  | Z.eqb _ _ = false => apply Z.eqb_neq in K
  end; lia.
Local Ltac gf_br :=
  gf_eqb32;
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      destruct c eqn:K; [ try (exfalso; gf_fin K) | try (exfalso; gf_fin K) ]
  end.
Local Ltac gf_sx :=
  repeat match goal with
         | |- context [sx32 (Z_to_bv 64 ?e)] => rewrite (sx32_small e) by lia
         end.

 
 
 
Lemma gf_entry_go : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p err again lo : Z) (P : machine_state -> Prop),
  a0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2^64 ->
  -2^31 <= err < 2^31 -> -2^31 <= again < 2^31 ->
  (err = 0 \/ err = -5 \/ again <> 0) ->
  rw_cells psegsS m (p + 76) [C4 (Z_to_bv 64 again)] -> rw_cells psegsS m (p + 120) [C4 (Z_to_bv 64 err)] ->
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 48 <= bv_unsigned sp ->
  bv_unsigned sp <= 2^47 -> bv_unsigned sp mod 16 = 0 -> p + 248 <= bv_unsigned sp - 48 ->
  (forall (a0' a1' : word) (m2 : mem) (fr0 : cell), csize fr0 = 8%nat ->
     munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m2 -> wmono psegsS m m2 -> mem_inv psegsS m2 ->
     stk psegsS m2 lo (bv_unsigned sp - 48) ->
     rw_cells psegsS m2 (bv_unsigned sp + -48) [fr0; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
     P (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0' a1' a2 a3 a4 a5 a6 a7
                (Z_to_bv 64 2) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gz_fetch + 56)) fc None m2 (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrPS.f_gz_fetch) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Ha0 Hp Hp2 Her Hag Hgo CAG CER MI ST LO0 LOSP SPHI SP16 PSP HP.
  subst a0.
  assert (C48 : lo <= bv_unsigned sp - Z.of_nat 48) by (change (Z.of_nat 48) with 48; lia).
  destruct (stk_carve psegsS m lo (bv_unsigned sp) 48 ST C48) as [ST48 (junk & FRJ)].
  change (Z.of_nat 48) with 48 in ST48, FRJ.
  replace (bv_unsigned sp - 48) with (bv_unsigned sp + -48) in ST48, FRJ by lia.
  pose proof (rw_cells_split_CB psegsS m (bv_unsigned sp + -48) [] 48 junk [] [8; 8; 8; 8; 8; 8]%nat FRJ ltac:(reflexivity)) as FR.
  cbn [mk_CB_cells app] in FR. clear FRJ.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)] m) as MUN.
  pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. gf_sx. zstep. zstep.
  destruct (Z.eq_dec err (-5)) as [E5|E5].
  - subst err. gf_br.
     
    zstep. apply evt_done.
    eapply HP; [| exact MUN| exact WM| exact MI| | exact FR]; [reflexivity|].
    replace (bv_unsigned sp - 48) with (bv_unsigned sp + -48) by lia. exact ST48.
  - gf_br.
     
    zstep.
    destruct (Z.eq_dec err 0) as [E0|E0].
    + subst err. gf_br. zstep. apply evt_done.
      eapply HP; [| exact MUN| exact WM| exact MI| | exact FR]; [reflexivity|].
      replace (bv_unsigned sp - 48) with (bv_unsigned sp + -48) by lia. exact ST48.
    + gf_br.
       
      zstep. gf_sx. zstep. gf_br. zstep. apply evt_done.
      eapply HP; [| exact MUN| exact WM| exact MI| | exact FR]; [reflexivity|].
      replace (bv_unsigned sp - 48) with (bv_unsigned sp + -48) by lia. exact ST48.
Qed.

 
 
 
Lemma gf_entry_ser : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p err again lo : Z) (P : machine_state -> Prop),
  a0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2^64 ->
  -2^31 <= err < 2^31 -> -2^31 <= again < 2^31 ->
  err <> 0 -> err <> -5 -> again = 0 ->
  rw_cells psegsS m (p + 76) [C4 (Z_to_bv 64 again)] -> rw_cells psegsS m (p + 120) [C4 (Z_to_bv 64 err)] ->
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 48 <= bv_unsigned sp ->
  bv_unsigned sp <= 2^47 -> bv_unsigned sp mod 16 = 0 -> p + 248 <= bv_unsigned sp - 48 ->
  (forall (a0' a1' : word) (m2 : mem) (fr0 : cell), csize fr0 = 8%nat ->
     munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m2 -> wmono psegsS m m2 -> mem_inv psegsS m2 ->
     stk psegsS m2 lo (bv_unsigned sp - 48) ->
     rw_cells psegsS m2 (bv_unsigned sp + -48) [fr0; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
     P (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (-1)) a0' a1' a2 a3 a4 a5
                a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gz_fetch + 388)) fc None m2 (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrPS.f_gz_fetch) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Ha0 Hp Hp2 Her Hag E0 E5 EA CAG CER MI ST LO0 LOSP SPHI SP16 PSP HP.
  subst a0.
  assert (C48 : lo <= bv_unsigned sp - Z.of_nat 48) by (change (Z.of_nat 48) with 48; lia).
  destruct (stk_carve psegsS m lo (bv_unsigned sp) 48 ST C48) as [ST48 (junk & FRJ)].
  change (Z.of_nat 48) with 48 in ST48, FRJ.
  replace (bv_unsigned sp - 48) with (bv_unsigned sp + -48) in ST48, FRJ by lia.
  pose proof (rw_cells_split_CB psegsS m (bv_unsigned sp + -48) [] 48 junk [] [8; 8; 8; 8; 8; 8]%nat FRJ ltac:(reflexivity)) as FR.
  cbn [mk_CB_cells app] in FR. clear FRJ.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)] m) as MUN.
  pose proof (wmono_refl psegsS m) as WM.
  zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. gf_sx. zstep. zstep. gf_br.
  zstep. gf_br.
   
  zstep. gf_sx. zstep. gf_br. zstep. zstep. apply evt_done.
  eapply HP; [| exact MUN| exact WM| exact MI| | exact FR]; [reflexivity|].
  replace (bv_unsigned sp - 48) with (bv_unsigned sp + -48) by lia. exact ST48.
Qed.

 
 
 
Lemma gf_exit : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (vra vs0 vs1 vs2 vs3 : word) (P : machine_state -> Prop),
  bv_unsigned sp + 48 <= 2^47 ->
  rw_cells psegsS m (bv_unsigned sp + 8) [C8 vs3; C8 vs2; C8 vs1; C8 vs0; C8 vra] ->
  P (MS (mkR vra (Z_to_bv 64 (bv_unsigned sp + 48)) gp tp t0 t1 t2 vs0 vs1 s1 a1 a2 a3 a4 a5 a6 a7 vs2 vs3 s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc vra) fc None m (seg_rom psegsS)) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_fetch + 388)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros SPHI FR HP.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  apply evt_done. exact HP.
Qed.

 
 
 
 
Lemma gf_head_look : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p how : Z) (P : machine_state -> Prop),
  s0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2^64 -> how = 0 ->
  rw_cells psegsS m (p + 72) [C4 (Z_to_bv 64 how)] ->
  P (MS (mkR (Z_to_bv 64 (AddrPS.f_gz_fetch + 116)) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_gz_look) fc None m (seg_rom psegsS)) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_fetch + 56)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hs0 Hp Hp2 Hh CH HP.
  subst s0.
  zstep. gf_sx. zstep. gf_br. zstep. zstep. apply evt_done. exact HP.
Qed.

 
Lemma gf_look_ret_err : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (rc : Z) (P : machine_state -> Prop),
  a0 = Z_to_bv 64 rc -> rc = -1 ->
  P (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (-1)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrPS.f_gz_fetch + 388)) fc None m (seg_rom psegsS)) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_fetch + 116)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Ha0 Hrc HP. subst a0.
  zstep. zstep. gf_br. apply evt_done. exact HP.
Qed.

Lemma gf_look_ret_look : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p rc how : Z) (P : machine_state -> Prop),
  a0 = Z_to_bv 64 rc -> -2^31 <= rc < 2^31 -> rc <> -1 -> s0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2^64 -> how = 0 ->
  rw_cells psegsS m (p + 72) [C4 (Z_to_bv 64 how)] ->
  (forall a0' : word,
     P (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 0) a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gz_fetch + 388)) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_fetch + 116)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Ha0 Rrc Hrc Hs0 Hp Hp2 Hh CH HP. subst a0 s0.
  zstep. zstep. gf_br.
   
  zstep. gf_sx. zstep. gf_br. zstep. zstep. apply evt_done. apply HP.
Qed.

Lemma gf_look_ret_go : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p rc how : Z) (P : machine_state -> Prop),
  a0 = Z_to_bv 64 rc -> -2^31 <= rc < 2^31 -> rc <> -1 -> s0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2^64 ->
  -2^31 <= how < 2^31 -> how <> 0 ->
  rw_cells psegsS m (p + 72) [C4 (Z_to_bv 64 how)] ->
  (forall a0' : word,
     P (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (-1)) a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gz_fetch + 132)) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_fetch + 116)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Ha0 Rrc Hrc Hs0 Hp Hp2 Rh Hh CH HP. subst a0 s0.
  zstep. zstep. gf_br.
  zstep. gf_sx. zstep. gf_br. apply evt_done. apply HP.
Qed.

 
 
 
Lemma gf_again_loop : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p have eof ai : Z) (P : machine_state -> Prop),
  s0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2^64 ->
  -2^31 <= have < 2^31 -> -2^31 <= eof < 2^31 -> -2^31 <= ai < 2^31 ->
  have = 0 -> (eof = 0 \/ ai <> 0) ->
  rw_cells psegsS m p [C4 (Z_to_bv 64 have)] -> rw_cells psegsS m (p + 88) [C4 (Z_to_bv 64 eof)] ->
  rw_cells psegsS m (p + 144) [C4 (Z_to_bv 64 ai)] ->
  (forall a0' : word,
     P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gz_fetch + 56)) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_fetch + 132)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hs0 Hp Hp2 Rh Re Ra Hh Hgo CH CE CA HP. subst s0.
  replace p with (p + 0) in CH by lia.
   
  zstep. gf_sx. zstep. gf_br. zstep. gf_sx. zstep.
  destruct (Z.eq_dec eof 0) as [E0|E0].
  - gf_br. apply evt_done. apply HP.
  - gf_br.
     
    zstep. gf_sx. zstep. gf_br. apply evt_done. apply HP.
Qed.

Lemma gf_again_ret : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p have eof ai : Z) (P : machine_state -> Prop),
  s0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2^64 ->
  -2^31 <= have < 2^31 -> -2^31 <= eof < 2^31 -> -2^31 <= ai < 2^31 ->
  (have <> 0 \/ (eof <> 0 /\ ai = 0)) ->
  rw_cells psegsS m p [C4 (Z_to_bv 64 have)] -> rw_cells psegsS m (p + 88) [C4 (Z_to_bv 64 eof)] ->
  rw_cells psegsS m (p + 144) [C4 (Z_to_bv 64 ai)] ->
  (forall a0' : word,
     P (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 0) a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gz_fetch + 388)) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_fetch + 132)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hs0 Hp Hp2 Rh Re Ra Hst CH CE CA HP. subst s0.
  replace p with (p + 0) in CH by lia.
  zstep. gf_sx. zstep.
  destruct (Z.eq_dec have 0) as [H0|H0].
  - gf_br.
     
    zstep. gf_sx. zstep. gf_br. zstep. gf_sx. zstep. gf_br. zstep.
     
    zstep. zstep. apply evt_done. apply HP.
  - gf_br. zstep. zstep. apply evt_done. apply HP.
Qed.

 
 
 
Lemma gf_decomp_ret_err : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (rc : Z) (P : machine_state -> Prop),
  a0 = Z_to_bv 64 rc -> rc = -1 ->
  P (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (-1)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrPS.f_gz_fetch + 388)) fc None m (seg_rom psegsS)) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_fetch + 96)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Ha0 Hrc HP. subst a0.
  zstep. zstep. gf_br. zstep. apply evt_done. exact HP.
Qed.

Lemma gf_decomp_ret_go : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (rc : Z) (P : machine_state -> Prop),
  a0 = Z_to_bv 64 rc -> -2^31 <= rc < 2^31 -> rc <> -1 ->
  P (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (-1)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrPS.f_gz_fetch + 132)) fc None m (seg_rom psegsS)) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_fetch + 96)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Ha0 Rrc Hrc HP. subst a0.
  zstep. zstep. gf_br. apply evt_done. exact HP.
Qed.

 
 
 
Lemma gf_swrap32 : forall z, -2^31 <= z < 2^31 -> bv_swrap 32 z = z.
Proof.
  intros z Hz. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32 / 2) with 2147483648. change (2 ^ Z.of_N 32) with 4294967296.
  rewrite Z.mod_small by lia. lia.
Qed.
 
Lemma gf_ltu : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> bv_ltu (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold bv_ltu. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2 ^ 64). rewrite !Z.mod_small by lia. reflexivity.
Qed.
 
Lemma gf_sgn64 : forall x, -2^63 <= x < 2^63 -> (x mod 2^64 + 2^63) mod 2^64 - 2^63 = x.
Proof.
  intros x Hx. rewrite (gf_mod64_s x) by lia.
  assert (E64 : 2 ^ 64 = 18446744073709551616) by reflexivity.
  assert (E63 : 2 ^ 63 = 9223372036854775808) by reflexivity.
  rewrite E64, E63 in *. destruct (Z.ltb_spec x 0) as [Hn|Hn].
  - replace (x + 18446744073709551616 + 9223372036854775808)
      with (x + 9223372036854775808 + 1 * 18446744073709551616) by lia.
    rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.
Lemma gf_lts : forall a b, -2^63 <= a < 2^63 -> -2^63 <= b < 2^63 -> bv_lts (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold bv_lts, bv_signed. rewrite !Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64 / 2) with (2 ^ 63). change (2 ^ Z.of_N 64) with (2 ^ 64).
  rewrite (gf_sgn64 a) by lia. rewrite (gf_sgn64 b) by lia. reflexivity.
Qed.
Local Ltac gf_finl K :=
  lazymatch type of K with
  | Z.ltb _ _ = true => apply Z.ltb_lt in K
  | Z.ltb _ _ = false => apply Z.ltb_ge in K
  | negb (Z.ltb _ _) = true => apply negb_true_iff in K; apply Z.ltb_ge in K
  | negb (Z.ltb _ _) = false => apply negb_false_iff in K; apply Z.ltb_lt in K
  end; lia.
Local Ltac gf_brl :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      destruct c eqn:K; [ try (exfalso; gf_finl K) | try (exfalso; gf_finl K) ]
  end.
 
Lemma gf_sext32 : forall r, -2^31 <= r < 2^31 -> bv_swrap 32 (r mod 18446744073709551616 + 0) = r.
Proof.
  intros r Hr. rewrite Z.add_0_r. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32 / 2) with 2147483648. change (2 ^ Z.of_N 32) with 4294967296.
  change 18446744073709551616 with (2 ^ 64). rewrite (gf_mod64_s r) by lia.
  change (2 ^ 64) with 18446744073709551616.
  destruct (Z.ltb_spec r 0) as [Hn|Hn].
  - replace (r + 18446744073709551616 + 2147483648) with (r + 2147483648 + 4294967296 * 4294967296) by lia.
    rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.
Lemma gf_sext32p : forall r, -2^31 <= r < 2^31 -> bv_swrap 32 (r mod 2 ^ 64 + 0) = r.
Proof. intros r Hr. exact (gf_sext32 r Hr). Qed.
 
Local Ltac gf_r0 r :=
  rewrite ?(gf_sext32 r) by lia; rewrite ?(gf_sext32p r) by lia;
  rewrite ?(Z.add_0_r r); rewrite ?(gf_swrap32 r) by lia;
  change z64 with (Z_to_bv 64 0);
  rewrite ?(gf_lts 0 r) by lia; rewrite ?(gf_lts r 0) by lia.

 
 
 
 
Lemma gf_head_decomp : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p how size oa : Z) (no ao : word) (P : machine_state -> Prop),
  s0 = Z_to_bv 64 p -> s2 = Z_to_bv 64 2 -> 0 < p -> p + 248 <= 2^64 -> how = 2 ->
  0 <= size <= 65536 -> 0 <= oa < 2^64 ->
  rw_cells psegsS m (p + 40) [C4 (Z_to_bv 64 size)] -> rw_cells psegsS m (p + 56) [C8 (Z_to_bv 64 oa)] ->
  rw_cells psegsS m (p + 72) [C4 (Z_to_bv 64 how)] ->
  rw_cells psegsS m (p + 160) [C8 no] -> rw_cells psegsS m (p + 168) [C4 ao] -> mem_inv psegsS m ->
  (forall m2 : mem,
     munch [(p + 160, p + 172)] m m2 -> wmono psegsS m m2 -> mem_inv psegsS m2 ->
     rw_cells psegsS m2 (p + 160) [C8 (Z_to_bv 64 oa)] -> rw_cells psegsS m2 (p + 168) [C4 (Z_to_bv 64 (2 * size))] ->
     P (MS (mkR (Z_to_bv 64 (AddrPS.f_gz_fetch + 96)) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) (Z_to_bv 64 oa) a2 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrPS.f_gz_decomp) fc None m2 (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_fetch + 56)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hs0 Hs2 Hp Hp2 Hh Rs Ro CS CO CH CNO CAO MI HP. subst s0 s2.
  pose proof (munch_refl [(p + 160, p + 172)] m) as MUN.
  pose proof (wmono_refl psegsS m) as WM.
   
  zstep. gf_sx. zstep. gf_br. zstep. gf_br.
   
  zstep. gf_sx. zstep. zstep. zstep. zstep.
   
  zstep. zstep. apply evt_done.
  eapply HP; [exact MUN| exact WM| exact MI| | ].
  - assumption.
  - assumption.
Qed.



Lemma gf_head_copy : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p how size oa : Z) (nx ag : word) (P : machine_state -> Prop),
  s0 = Z_to_bv 64 p -> s2 = Z_to_bv 64 2 -> 0 < p -> p + 248 <= 2^64 -> how = 1 ->
  0 <= size <= 65536 -> 0 <= oa < 2^64 ->
  rw_cells psegsS m (p + 8) [C8 nx] ->
  rw_cells psegsS m (p + 40) [C4 (Z_to_bv 64 size)] -> rw_cells psegsS m (p + 56) [C8 (Z_to_bv 64 oa)] ->
  rw_cells psegsS m (p + 72) [C4 (Z_to_bv 64 how)] -> rw_cells psegsS m (p + 76) [C4 ag] -> mem_inv psegsS m ->
  (forall m2 : mem,
     munch [(p + 8, p + 16); (p + 76, p + 80)] m m2 -> wmono psegsS m m2 -> mem_inv psegsS m2 ->
     rw_cells psegsS m2 (p + 8) [C8 (Z_to_bv 64 oa)] -> rw_cells psegsS m2 (p + 76) [C4 (Z_to_bv 64 0)] ->
     P (MS (mkR (Z_to_bv 64 (AddrPS.f_gz_fetch + 192)) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 size) (Z_to_bv 64 1) a2 a3 a4 a5
                a6 a7 (Z_to_bv 64 oa) (Z_to_bv 64 (2 * size)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrPS.f___errno_location) fc None m2 (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_fetch + 56)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hs0 Hs2 Hp Hp2 Hh Rs Ro CN CS CO CH CA MI HP. subst s0 s2.
  pose proof (munch_refl [(p + 8, p + 16); (p + 76, p + 80)] m) as MUN.
  pose proof (wmono_refl psegsS m) as WM.
   
  zstep. gf_sx. zstep. gf_br. zstep. gf_br. zstep. zstep. gf_br.
   
  zstep. zstep. gf_sx. zstep. zstep. zstep.
   
  zstep.
  replace (bv_swrap 32 (Z.shiftl size 1)) with (2 * size)
    by (rewrite Z.shiftl_mul_pow2 by lia; rewrite gf_swrap32 by lia; lia).
  apply evt_done.
  eapply HP; [exact MUN| exact WM| exact MI| exact CN| exact CA].
Qed.

 
 
 
 
Lemma gf_copy_errno_ret : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ea : Z) (ev hv : word) (P : machine_state -> Prop),
  s0 = Z_to_bv 64 p -> a0 = Z_to_bv 64 ea -> 0 < p -> p + 248 <= 2^64 -> 0 <= ea -> ea + 4 <= 2^64 ->
  (ea + 4 <= p \/ p + 248 <= ea) ->
  rw_cells psegsS m ea [C4 ev] -> rw_cells psegsS m p [C4 hv] -> mem_inv psegsS m ->
  (forall m2 : mem,
     munch [(ea, ea + 4); (p, p + 4)] m m2 -> wmono psegsS m m2 -> mem_inv psegsS m2 ->
     rw_cells psegsS m2 ea [C4 (Z_to_bv 64 0)] -> rw_cells psegsS m2 p [C4 (Z_to_bv 64 0)] ->
     P (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 ea) a0 (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gz_fetch + 208)) fc None m2 (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_fetch + 192)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hs0 Ha0 Hp Hp2 He He2 Hd CE CH MI HP. subst s0 a0.
  pose proof (munch_refl [(ea, ea + 4); (p, p + 4)] m) as MUN.
  pose proof (wmono_refl psegsS m) as WM.
  replace ea with (ea + 0) in CE by lia. replace p with (p + 0) in CH by lia.
   
  zstep. zstep. zstep. zstep. apply evt_done.
  replace (ea + 0) with ea in CE by lia. replace (p + 0) with p in CH by lia.
  eapply HP; [exact MUN| exact WM| exact MI| exact CE| exact CH].
Qed.

 
Lemma gf_copy_read_call : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p fd oa len got : Z) (P : machine_state -> Prop),
  s0 = Z_to_bv 64 p -> s2 = Z_to_bv 64 oa -> s3 = Z_to_bv 64 len -> a1 = Z_to_bv 64 got ->
  0 < p -> p + 248 <= 2^64 -> -2^31 <= fd < 2^31 -> 0 <= oa -> oa + len <= 2^64 ->
  0 <= got < len -> len < 2^30 ->
  rw_cells psegsS m (p + 28) [C4 (Z_to_bv 64 fd)] ->
  P (MS (mkR (Z_to_bv 64 (AddrPS.f_gz_fetch + 244)) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 fd) (Z_to_bv 64 (oa + got))
             (Z_to_bv 64 (len - got)) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_tramp_sys_read) fc None m (seg_rom psegsS)) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_fetch + 208)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hs0 Hs2 Hs3 Ha1 Hp Hp2 Rf Ro Ro2 Rg Rl CF HP. subst s0 s2 s3 a1.
   
  zstep. zstep. zstep.
  rewrite (gf_swrap32 (len - got)) by lia.
  rewrite (gf_ltu (len - got) 1073741824) by lia.
  gf_brl.
   
  zstep. gf_sx. zstep. zstep. zstep. zstep.
  rewrite (Z.mod_small got) by lia.
  apply evt_done. exact HP.
Qed.

 
Lemma gf_copy_ret_more : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p len got r : Z) (P : machine_state -> Prop),
  s0 = Z_to_bv 64 p -> s3 = Z_to_bv 64 len -> a0 = Z_to_bv 64 r ->
  0 < p -> p + 248 <= 2^64 -> 0 <= got -> 0 < r -> got + r < len -> len < 2^30 ->
  rw_cells psegsS m p [C4 (Z_to_bv 64 got)] -> mem_inv psegsS m ->
  (forall m2 : mem,
     munch [(p, p + 4)] m m2 -> wmono psegsS m m2 -> mem_inv psegsS m2 ->
     rw_cells psegsS m2 p [C4 (Z_to_bv 64 (got + r))] ->
     P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (got + r)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gz_fetch + 208)) fc None m2 (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_fetch + 244)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hs0 Hs3 Ha0 Hp Hp2 Rg Rr Rs Rl CH MI HP. subst s0 s3 a0.
  pose proof (munch_refl [(p, p + 4)] m) as MUN.
  pose proof (wmono_refl psegsS m) as WM.
  replace p with (p + 0) in CH by lia.
   
  zstep. zstep. gf_r0 r. gf_brl.
   
  zstep. gf_sx. zstep. rewrite (gf_swrap32 (got + r)) by lia. zstep. zstep.
  rewrite (gf_ltu (got + r) len) by lia. gf_brl.
  apply evt_done. replace (p + 0) with p in CH by lia.
  eapply HP; [exact MUN| exact WM| exact MI| exact CH].
Qed.

 
Lemma gf_copy_ret_full : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p len got r : Z) (P : machine_state -> Prop),
  s0 = Z_to_bv 64 p -> s3 = Z_to_bv 64 len -> a0 = Z_to_bv 64 r ->
  0 < p -> p + 248 <= 2^64 -> 0 <= got -> 0 < r -> len <= got + r -> got + r < 2^31 -> 0 <= len < 2^30 ->
  rw_cells psegsS m p [C4 (Z_to_bv 64 got)] -> mem_inv psegsS m ->
  (forall m2 : mem,
     munch [(p, p + 4)] m m2 -> wmono psegsS m m2 -> mem_inv psegsS m2 ->
     rw_cells psegsS m2 p [C4 (Z_to_bv 64 (got + r))] ->
     P (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 0) a0 (Z_to_bv 64 (got + r)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gz_fetch + 388)) fc None m2 (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_fetch + 244)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hs0 Hs3 Ha0 Hp Hp2 Rg Rr Rs Rs2 Rl CH MI HP. subst s0 s3 a0.
  pose proof (munch_refl [(p, p + 4)] m) as MUN.
  pose proof (wmono_refl psegsS m) as WM.
  replace p with (p + 0) in CH by lia.
  zstep. zstep. gf_r0 r. gf_brl.
  zstep. gf_sx. zstep. rewrite (gf_swrap32 (got + r)) by lia. zstep. zstep.
  rewrite (gf_ltu (got + r) len) by lia. gf_brl.
   
  zstep. zstep.
  apply evt_done. replace (p + 0) with p in CH by lia.
  eapply HP; [exact MUN| exact WM| exact MI| exact CH].
Qed.

 
Lemma gf_copy_ret_eof : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p r : Z) (ef : word) (P : machine_state -> Prop),
  s0 = Z_to_bv 64 p -> a0 = Z_to_bv 64 r -> 0 < p -> p + 248 <= 2^64 -> r = 0 ->
  rw_cells psegsS m (p + 88) [C4 ef] -> mem_inv psegsS m ->
  (forall (a1' : word) (m2 : mem),
     munch [(p + 88, p + 92)] m m2 -> wmono psegsS m m2 -> mem_inv psegsS m2 ->
     rw_cells psegsS m2 (p + 88) [C4 (Z_to_bv 64 1)] ->
     P (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 0) (Z_to_bv 64 1) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gz_fetch + 388)) fc None m2 (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_fetch + 244)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hs0 Ha0 Hp Hp2 Rr CE MI HP. subst s0 a0.
  pose proof (munch_refl [(p + 88, p + 92)] m) as MUN.
  pose proof (wmono_refl psegsS m) as WM.
  zstep. zstep. gf_r0 r. gf_brl.
   
  zstep. gf_r0 r. gf_brl. zstep. zstep. zstep. zstep.
  apply evt_done. eapply HP; [exact MUN| exact WM| exact MI| exact CE].
Qed.

 
Lemma gf_copy_ret_err : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (r : Z) (P : machine_state -> Prop),
  a0 = Z_to_bv 64 r -> -2^31 <= r < 0 ->
  (forall a1' : word,
     P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gz_fetch + 332)) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_fetch + 244)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Ha0 Rr HP. subst a0.
  zstep. zstep. gf_r0 r. gf_brl. zstep. gf_r0 r. gf_brl.
  apply evt_done. apply HP.
Qed.

 
 
 
 
Lemma gf_copy_err_other : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (ea e : Z) (P : machine_state -> Prop),
  s1 = Z_to_bv 64 ea -> 0 <= ea -> ea + 4 <= 2^64 -> -2^31 <= e < 2^31 -> e <> 11 ->
  rw_cells psegsS m ea [C4 (Z_to_bv 64 e)] ->
  P (MS (mkR (Z_to_bv 64 (AddrPS.f_gz_fetch + 368)) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 e) (Z_to_bv 64 11) a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_strerror) fc None m (seg_rom psegsS)) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_fetch + 332)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hs1 He He2 Re Ne CE HP. subst s1.
  replace ea with (ea + 0) in CE by lia.
   
  zstep. gf_sx. zstep. zstep. gf_br. zstep.
  apply evt_done. exact HP.
Qed.

 
Lemma gf_copy_err_again_ret : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ea e got : Z) (ag : word) (P : machine_state -> Prop),
  s0 = Z_to_bv 64 p -> s1 = Z_to_bv 64 ea -> 0 < p -> p + 248 <= 2^64 -> 0 <= ea -> ea + 4 <= 2^64 ->
  (ea + 4 <= p \/ p + 248 <= ea) -> e = 11 -> 0 < got < 2^31 ->
  rw_cells psegsS m ea [C4 (Z_to_bv 64 e)] -> rw_cells psegsS m p [C4 (Z_to_bv 64 got)] ->
  rw_cells psegsS m (p + 76) [C4 ag] -> mem_inv psegsS m ->
  (forall m2 : mem,
     munch [(p + 76, p + 80)] m m2 -> wmono psegsS m m2 -> mem_inv psegsS m2 ->
     rw_cells psegsS m2 (p + 76) [C4 (Z_to_bv 64 1)] ->
     P (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 0) (Z_to_bv 64 got) (Z_to_bv 64 1) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gz_fetch + 388)) fc None m2 (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_fetch + 332)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hs0 Hs1 Hp Hp2 He He2 Hd Ee Rg CE CH CA MI HP. subst s0 s1.
  pose proof (munch_refl [(p + 76, p + 80)] m) as MUN.
  pose proof (wmono_refl psegsS m) as WM.
  replace ea with (ea + 0) in CE by lia. replace p with (p + 0) in CH by lia.
   
  zstep. gf_sx. zstep. zstep. gf_br.
  zstep. gf_sx. zstep. zstep. zstep. gf_br.
   
  zstep. zstep.
  apply evt_done. eapply HP; [exact MUN| exact WM| exact MI| exact CA].
Qed.

 
Lemma gf_copy_err_again_err : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ea e got : Z) (ag : word) (P : machine_state -> Prop),
  s0 = Z_to_bv 64 p -> s1 = Z_to_bv 64 ea -> 0 < p -> p + 248 <= 2^64 -> 0 <= ea -> ea + 4 <= 2^64 ->
  (ea + 4 <= p \/ p + 248 <= ea) -> e = 11 -> got = 0 ->
  rw_cells psegsS m ea [C4 (Z_to_bv 64 e)] -> rw_cells psegsS m p [C4 (Z_to_bv 64 got)] ->
  rw_cells psegsS m (p + 76) [C4 ag] -> mem_inv psegsS m ->
  (forall m2 : mem,
     munch [(p + 76, p + 80)] m m2 -> wmono psegsS m m2 -> mem_inv psegsS m2 ->
     rw_cells psegsS m2 (p + 76) [C4 (Z_to_bv 64 1)] ->
     P (MS (mkR (Z_to_bv 64 (AddrPS.f_gz_fetch + 368)) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 e) (Z_to_bv 64 1) a2 a3 a4 a5 a6
                a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrPS.f_strerror) fc None m2 (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_fetch + 332)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hs0 Hs1 Hp Hp2 He He2 Hd Ee Rg CE CH CA MI HP. subst s0 s1.
  pose proof (munch_refl [(p + 76, p + 80)] m) as MUN.
  pose proof (wmono_refl psegsS m) as WM.
  replace ea with (ea + 0) in CE by lia. replace p with (p + 0) in CH by lia.
  zstep. gf_sx. zstep. zstep. gf_br.
  zstep. gf_sx. zstep. zstep. zstep. gf_br.
   
  zstep. gf_sx. zstep.
  apply evt_done. eapply HP; [exact MUN| exact WM| exact MI| exact CA].
Qed.

 
Lemma gf_copy_strerr_ret : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (P : machine_state -> Prop),
  P (MS (mkR (Z_to_bv 64 (AddrPS.f_gz_fetch + 388)) sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (-1)) s0 (Z_to_bv 64 (-1)) a0 a3 a4 a5 a6
             a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_gz_error) fc None m (seg_rom psegsS)) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_fetch + 368)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros HP.
  zstep. zstep. zstep. zstep. zstep.
  apply evt_done. exact HP.
Qed.

 
 
 
Lemma gf_errno_location : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (P : machine_state -> Prop),
  164 <= bv_unsigned tp ->
  P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (bv_unsigned tp + -164)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6)
        F (ret_pc ra) fc None m (seg_rom psegsS)) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrPS.f___errno_location) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros HT HP.
  zstep. zstep. zstep.
  apply evt_done. exact HP.
Qed.
