From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require MainEntry.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Definition jV (usp : Z) (V : nat -> Z) (n : nat) : Z :=
  if Nat.eqb n 0 then usp / 32768
  else if Nat.eqb n 6 then usp mod 32768 / 16
  else if Nat.eqb n 91 then V 78%nat
  else if Nat.eqb n 220 then V 207%nat
  else if Nat.eqb n 221 then V 208%nat
  else if Nat.eqb n 222 then V 209%nat
  else if Nat.eqb n 239 then V 226%nat
  else if Nat.eqb n 240 then V 227%nat
  else if Nat.eqb n 241 then V 228%nat
  else if Nat.eqb n 258 then V 245%nat
  else if Nat.eqb n 323 then V 310%nat
  else if Nat.eqb n 406 then V 377%nat
  else if Nat.eqb n 485 then V 453%nat
  else if Nat.eqb n 486 then V 454%nat
  else if Nat.eqb n 503 then V 471%nat
  else if Nat.eqb n 584 then V 2680%nat
  else V n.

Definition jL (usp : Z) (V : nat -> Z) (U : list (list Z)) : ABase.alayout := ABase.mkALayout (jV usp V) true U.

Lemma jL_sp0 : forall usp V U, usp mod 16 = 0 -> ABase.al_sp0 (jL usp V U) = usp.
Proof.
  intros usp V U H. unfold ABase.al_sp0, jL. cbn [ABase.al_V]. unfold jV. cbn [Nat.eqb].
  Z.div_mod_to_equations. lia.
Qed.

Lemma jV_91 : forall usp V, jV usp V 91 = V 78%nat. Proof. reflexivity. Qed.
Lemma jV_220 : forall usp V, jV usp V 220 = V 207%nat. Proof. reflexivity. Qed.
Lemma jV_221 : forall usp V, jV usp V 221 = V 208%nat. Proof. reflexivity. Qed.
Lemma jV_222 : forall usp V, jV usp V 222 = V 209%nat. Proof. reflexivity. Qed.
Lemma jV_239 : forall usp V, jV usp V 239 = V 226%nat. Proof. reflexivity. Qed.
Lemma jV_240 : forall usp V, jV usp V 240 = V 227%nat. Proof. reflexivity. Qed.
Lemma jV_241 : forall usp V, jV usp V 241 = V 228%nat. Proof. reflexivity. Qed.
Lemma jV_258 : forall usp V, jV usp V 258 = V 245%nat. Proof. reflexivity. Qed.
Lemma jV_323 : forall usp V, jV usp V 323 = V 310%nat. Proof. reflexivity. Qed.
Lemma jV_406 : forall usp V, jV usp V 406 = V 377%nat. Proof. reflexivity. Qed.
Lemma jV_485 : forall usp V, jV usp V 485 = V 453%nat. Proof. reflexivity. Qed.
Lemma jV_486 : forall usp V, jV usp V 486 = V 454%nat. Proof. reflexivity. Qed.
Lemma jV_503 : forall usp V, jV usp V 503 = V 471%nat. Proof. reflexivity. Qed.
Lemma jV_584 : forall usp V, jV usp V 584 = V 2680%nat. Proof. reflexivity. Qed.

Record j2at (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model) : Prop := J2AT {
  j_V : forall n, 0 <= V n < 2 ^ 64;
  j_V0 : V 0%nat = bv_unsigned (en_sp en) / 32768;
  j_V6 : V 6%nat = bv_unsigned (en_sp en) mod 4096 / 16;
  j_V10 : V 10%nat = bv_unsigned (en_sp en) mod 32768 / 4096;
  j_Vsp : 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat = bv_unsigned (en_sp en);
  j_V1 : V 1%nat = Z.of_nat (length (in_argv inp));
  j_V2 : V 2%nat = Z.of_nat (length (in_envp inp));
  j_V3 : V 3%nat = Z.of_nat (length (nth 0 (in_argv inp) []));
  j_V7 : V 7%nat = Z.of_nat (length (nth 1 (in_argv inp) []));
  j_V4 : V 4%nat = MainEntry.Wblk en inp;
  j_V5 : V 5%nat = bv_unsigned (en_brk en) / 4096;
  j_V8 : V 8%nat = bv_unsigned (in_uid inp);
  j_V9 : V 9%nat = bv_unsigned (in_hwcap inp);
  j_mf : Forall (mfact_ok asegs V m) (asan_mem_facts ++ MainEntry.asan_mem_facts_w w);
  j_pf : Forall (pfact_ok V) (asan_pure_facts ++ MainEntry.asan_pure_facts_w w);
  j_inv : mem_inv asegs m;

  j_stk : stk asegs m (bv_unsigned (en_sp en) - MainEntry.A_STKW) (bv_unsigned (en_sp en));
  j_hid : forall a, MainEntry.hidden_arg en inp a -> m (wa a) = MainEntry.launch_mem en inp (wa a);
  j_sh0 : MainEntry.ashadow0 V m;
  j_mod : MainEntry.amodel V (en_sp en) (in_fs inp) (in_cwd inp) (in_channel_reader inp) mo;

  j_argv : MainEntry.argv_cells en inp m;

  j_auxv : MainEntry.auxv_cells en inp m }.

Lemma j2at_of : forall en inp ms mo, MainEntry.amain_at en inp ms mo -> exists w V m, j2at en inp w V m mo.
Proof.
  intros en inp ms mo (w & V & m & _ & HV & (E0 & E6 & E10 & Esp & E1 & E2 & E3 & E7 & E4 & E5 & E8 & E9)
                         & MF & PF & MI & ST & HID & SH0 & AM & AC & AX).
  exists w, V, m. constructor; assumption.
Qed.

Section Stack.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.

  Lemma j_usp : 0x7fff80000000 <= bv_unsigned (en_sp en) <= 0x800000000000 /\ bv_unsigned (en_sp en) mod 16 = 0.
  Proof. destruct (MainEntry.am_usp _ _ _ _ (j_mod _ _ _ _ _ _ J)) as (A & B & C). lia. Qed.

  Lemma j_stk_main : forall lo, bv_unsigned (en_sp en) - MainEntry.A_STKW <= lo <= bv_unsigned (en_sp en) - 48 ->
    stk asegs m lo (bv_unsigned (en_sp en) - 48).
  Proof.
    intros lo Hlo. pose proof (j_stk _ _ _ _ _ _ J) as ST.
    destruct (stk_split asegs m _ lo _ ST ltac:(lia)) as [_ ST2].
    destruct (stk_split asegs m lo (bv_unsigned (en_sp en) - 48) _ ST2 ltac:(lia)) as [ST3 _]. exact ST3.
  Qed.
End Stack.

Definition tie_2680_b (f : mfact) : bool :=
  match f with
  | MCell (ZLit a) _ (ZMul (ZLit c) (ZV k)) =>
      Z.eqb a AddrAU.d__ZZN6__asanL18GlobalsByIndicatorEmE11placeholder && Z.eqb c 4096 && Nat.eqb k 2680
  | _ => false
  end.
Lemma jV_584_cell_fact : exists f, In f asan_mem_facts /\ tie_2680_b f = true.
Proof. apply existsb_exists. vm_compute. reflexivity. Qed.
Lemma jV_584_vis_first : fst (hd (ZLit 0, ZLit 0) asan_vis_app) = ZMul (ZLit 4096) (ZV 2680%nat).
Proof. vm_compute. reflexivity. Qed.
