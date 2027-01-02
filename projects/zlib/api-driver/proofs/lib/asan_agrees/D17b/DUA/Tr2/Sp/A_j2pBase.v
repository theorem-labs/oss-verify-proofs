(*                        r2 edition (              rename map; claim               ) of tree T's D17b/DUA/Sp/A_j2pBase.v md5               *)
(*            (J2-P,           ;          ;       's line       ): the pre of main() on ASan (      's
   DUA/Sp/A_mainStmt.amain_preA) from the start-up's facts at main's entry (AS/MainEntry.amain_at). This file holds the
   base: [j2at], amain_at without its register equation; the layout J2-P chooses, [jL]; the stack fields.
   - The ASan layer (AsanW/ABase, ARep, AMalloc_iface, ASec) reads al_V at 0, 6, 91, 220-222, 239-241, 258, 323, 406,
     485, 486, 503 and 584. Those are an older start-up's indices. In this start-up (MainFactsAsan, HS_asan2) the same
     mmaps are V 78, 207-209, 226-228, 245, 310, 377, 453, 454, 471 (matched by the mmap ledger's sizes) and, for 584,
     the V index of the ledger's FIRST map (the start-up's last page-multiple mmap), read off asan_ledger by [jV_top_idx]
     ([jV_top_idx_2680]: it is V 2680 in this start-up). [jV] re-indexes, and sets the 0 / 6 entries so that al_sp0 is
     main's entry sp + 48 (= usp). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import MainExport MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require MainEntry.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg ABase.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

(** the V index of the mmap ledger's first map (its base is a page multiple of one start-up variable) *)
Definition jV_top_idx : nat :=
  match asan_ledger with
  | LMap (ZMul (ZLit _) (ZV k)) _ _ :: _ => k
  | _ => 0%nat
  end.

Lemma jV_top_idx_2680 : jV_top_idx = 2680%nat.
Proof. reflexivity. Qed.

(** the start-up's V, re-indexed for the ASan layer *)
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
  else if Nat.eqb n 584 then V jV_top_idx
  else V n.

(** the layout: the re-indexed V, the trace list U J2-P's caller picks *)
Definition jL (usp : Z) (V : nat -> Z) (U : list (list Z)) : ABase.alayout := ABase.mkALayout (jV usp V) true U.

Lemma jL_sp0 : forall usp V U, usp mod 16 = 0 -> ABase.al_sp0 (jL usp V U) = usp.
Proof.
  intros usp V U H. unfold ABase.al_sp0, jL. cbn [ABase.al_V]. unfold jV. cbn [Nat.eqb].
  Z.div_mod_to_equations. lia.
Qed.

(** the re-indexed entries, one equation each (by computation) *)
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

(** amain_at, without its register equation (the w / V / m it names are J2-P's inputs) *)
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
  (*                       (lps          launch block,                                   items 1 and 3): the zero
     stack window is [sp - A_STKW, sp) (was 8 MiB); the hidden bytes read back the new launch block *)
  j_stk : stk asegs m (bv_unsigned (en_sp en) - MainEntry.A_STKW) (bv_unsigned (en_sp en));
  j_hid : forall a, MainEntry.hidden_arg en inp a -> m (wa a) = MainEntry.launch_mem en inp (wa a);
  j_sh0 : MainEntry.ashadow0 V m;
  j_mod : MainEntry.amodel V (en_sp en) (in_fs inp) (in_cwd inp) (in_channel_reader inp) mo;   (*            (item 3 step 2): at in_cwd inp *)
  (*           : NEW, the argv[0] / argv[1] pointer cells (MainEntry.argv_cells) *)
  j_argv : MainEntry.argv_cells en inp m;
  (*                       (G1a): NEW, the auxv cells (MainEntry.auxv_cells) *)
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

  (** main's stack: any floor at or above the start-up's floor sp - A_STKW (          : was sp - 8 MiB) *)
  Lemma j_stk_main : forall lo, bv_unsigned (en_sp en) - MainEntry.A_STKW <= lo <= bv_unsigned (en_sp en) - 48 ->
    stk asegs m lo (bv_unsigned (en_sp en) - 48).
  Proof.
    intros lo Hlo. pose proof (j_stk _ _ _ _ _ _ J) as ST.
    destruct (stk_split asegs m _ lo _ ST ltac:(lia)) as [_ ST2].
    destruct (stk_split asegs m lo (bv_unsigned (en_sp en) - 48) _ ST2 ltac:(lia)) as [ST3 _]. exact ST3.
  Qed.
End Stack.
