(* The composition's glob_shzA (GlobShzTopA.glob_shzTopA) at main's entry: every ASan global's shadow as the
   start-up's registration left it (GlobShzA.glob_shz_tabA: a RELRO global, or zero granules and a partial last one), the
   three shadow windows writable, glob_shzS and dsl.c's statics' writable shadow (A_j2pShz). The start-up's literal
   shadow facts, read by A_j2pShz's readers; both worlds agree. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import MainExport MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem Cells Step Frame Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA ShadowWrA LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtA SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require GlobShzTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pBase A_j2pStk A_j2pShd A_j2pShz.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section JGSH.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.

  Ltac gshz :=
    lazymatch goal with |- shz _ _ ?P ?len =>
      let r := eval vm_compute in (lit_at (shadow_of (P + len - 1))) in
      exists r; split; [unfold shz_last_ok; first [left; reflexivity
                                                  | right; split; [split; vm_compute; intro; discriminate
                                                                  | vm_compute; reflexivity]]
                       | apply (j_u8ro en inp w V m mo J); [vm_compute; reflexivity
                                                           | vm_compute; intro; discriminate
                                                           | vm_compute; intro; discriminate]]
    end.
  Ltac gshw := unfold shw; apply (j_wr en inp w V m mo J); [vm_compute; reflexivity | vm_compute; intro; discriminate].

  Lemma j_gsh_tab : GlobShzA.glob_shz_tabA m.
  Proof.
    unfold GlobShzA.glob_shz_tabA. split; [|split; [gshw|split; [gshw|gshw]]].
    unfold GlobShzA.ASAN_GLOBALS_A.
    (* (C) row 9m: each of the 167 globals that are not RELRO has its shadow given by at most TWO start-up facts:
       ONE zero range (MZeroC) for every shadow byte but the last, and, when the last granule is partial, ONE
       one-byte cell (MCell) holding the last byte. Those facts are taken ONCE each (j_find) and the zero range's
       statement is used for the whole run, in place of [gshz]'s computed check that looks every shadow byte up in
       the 1,572 facts (each of those look-ups ends at these same facts). The same shadow bytes, the same facts,
       nothing else. SZ: the last byte is 0 (one zero range gives all). SC: the last byte is r <> 0 (the cell; the
       zero range for the bytes before it, if any). *)
    assert (SZ : forall P len b k,
               existsb (mfact_eqb (MZeroC (ZLit b) k)) asan_mem_facts
               && (b <=? shadow_of P) && (shadow_of P + Z.of_nat (nshz P len) <=? b + k)
               && (0 <? Z.of_nat (nshz P len)) = true ->
               shz psegs m P len).
    { intros P len b k H.
      apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
      apply Z.leb_le in H2. apply Z.leb_le in H3. apply Z.ltb_lt in H4.
      pose proof (j_find en inp w V m mo J _ H1) as HF.
      cbn [mfact_ok zv] in HF. destruct HF as [[_ B] _].
      cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. unfold zeros in B.
      destruct B as (B1 & B2 & B). rewrite repeat_length in B2.
      unfold shz. exists 0. split; [left; reflexivity|].
      unfold u8ro, shz_bytes.
      assert (L : length (repeat (Z_to_bv 8 0) (Nat.pred (nshz P len)) ++ [Z_to_bv 8 0]) = nshz P len)
        by (rewrite length_app, repeat_length; cbn [length]; lia).
      split; [lia|]. split; [rewrite L; lia|].
      intros i Hi. rewrite L in Hi.
      rewrite <- repeat_cons.
      change (Z_to_bv 8 0 :: repeat (Z_to_bv 8 0) (Nat.pred (nshz P len)))
        with (repeat (Z_to_bv 8 0) (S (Nat.pred (nshz P len)))).
      rewrite nth_error_repeat by lia.
      specialize (B (Z.to_nat (shadow_of P - b + Z.of_nat i))). rewrite repeat_length in B.
      rewrite Z2Nat.id in B by lia. rewrite nth_error_repeat in B by lia.
      replace (shadow_of P + Z.of_nat i) with (b + (shadow_of P - b + Z.of_nat i)) by lia.
      apply B. lia. }
    assert (SC : forall P len b k r,
               ((Nat.pred (nshz P len) =? 0)%nat
                || existsb (mfact_eqb (MZeroC (ZLit b) k)) asan_mem_facts
                   && (b <=? shadow_of P) && (shadow_of P + Z.of_nat (Nat.pred (nshz P len)) <=? b + k))
               && existsb (mfact_eqb (MCell (ZLit (shadow_of P + Z.of_nat (Nat.pred (nshz P len)))) 1 (ZLit r)))
                          asan_mem_facts
               && (0 <=? shadow_of P) && (1 <=? r) && (r <=? 7) && ((P + len - 1) mod 8 <? r) = true ->
               shz psegs m P len).
    { intros P len b k r H.
      apply andb_prop in H as [H H6]. apply andb_prop in H as [H H5]. apply andb_prop in H as [H H4].
      apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
      apply Z.leb_le in H3. apply Z.leb_le in H4. apply Z.leb_le in H5. apply Z.ltb_lt in H6.
      pose proof (j_find en inp w V m mo J _ H2) as HC.
      cbn [mfact_ok zv cellw] in HC. destruct HC as [[_ C] _].
      cbn [cells_bytes cbytes] in C. rewrite app_nil_r in C. destruct C as (_ & C2 & C).
      specialize (C 0%nat ltac:(cbn [length]; lia)). cbn [nth_error length] in C, C2.
      change (Z.of_nat 0) with 0 in C. rewrite Z.add_0_r in C.
      assert (BZ : forall i, (i < Nat.pred (nshz P len))%nat ->
                     mrd psegs m (wa (shadow_of P + Z.of_nat i)) = Some (Z_to_bv 8 0)).
      { apply orb_prop in H1 as [E|H1]; [apply Nat.eqb_eq in E; intros i Hi; lia|].
        apply andb_prop in H1 as [H1 H8]. apply andb_prop in H1 as [H1 H7].
        apply Z.leb_le in H7. apply Z.leb_le in H8.
        pose proof (j_find en inp w V m mo J _ H1) as HF.
        cbn [mfact_ok zv] in HF. destruct HF as [[_ B] _].
        cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. unfold zeros in B.
        destruct B as (_ & _ & B). intros i Hi.
        specialize (B (Z.to_nat (shadow_of P - b + Z.of_nat i))). rewrite repeat_length in B.
        rewrite Z2Nat.id in B by lia. rewrite nth_error_repeat in B by lia.
        replace (shadow_of P + Z.of_nat i) with (b + (shadow_of P - b + Z.of_nat i)) by lia.
        apply B. lia. }
      unfold shz. exists r. split; [right; lia|].
      unfold u8ro, shz_bytes.
      assert (L : length (repeat (Z_to_bv 8 0) (Nat.pred (nshz P len)) ++ [Z_to_bv 8 r])
                  = S (Nat.pred (nshz P len)))
        by (rewrite length_app, repeat_length; cbn [length]; lia).
      split; [lia|]. split; [rewrite L; lia|].
      intros i Hi. rewrite L in Hi.
      destruct (Nat.eq_dec i (Nat.pred (nshz P len))) as [->|Ne].
      - rewrite nth_error_app2 by (rewrite repeat_length; lia).
        rewrite repeat_length, Nat.sub_diag. exact C.
      - rewrite nth_error_app1 by (rewrite repeat_length; lia).
        rewrite nth_error_repeat by lia. apply BZ. lia. }
    do 40 (apply Forall_cons;
      [cbn [fst snd];
       first [left; unfold GlobShzA.relro_globA; lia
             | right;
               lazymatch goal with |- shz _ _ ?P ?len =>
                 let A := eval vm_compute in (shadow_of P) in
                 let n0 := eval vm_compute in (Z.of_nat (Nat.pred (nshz P len))) in
                 let r := eval vm_compute in (lit_at (shadow_of (P + len - 1))) in
                 let e := eval vm_compute in (if r =? 0 then 1 else 0) in
                 let oz := eval vm_compute in
                     (List.find (fun f => match f with
                                          | MZeroC (ZLit b) k => (b <=? A) && (A + n0 + e <=? b + k)
                                          | _ => false
                                          end) asan_mem_facts) in
                 lazymatch r with
                 | 0 => lazymatch oz with
                        | Some (MZeroC (ZLit ?b) ?k) => apply (SZ P len b k); vm_compute; reflexivity
                        end
                 | _ => lazymatch oz with
                        | Some (MZeroC (ZLit ?b) ?k) => apply (SC P len b k r); vm_compute; reflexivity
                        | _ => apply (SC P len 0 0 r); vm_compute; reflexivity
                        end
                 end
               end]
      |]).
    do 40 (apply Forall_cons;
      [cbn [fst snd];
       first [left; unfold GlobShzA.relro_globA; lia
             | right;
               lazymatch goal with |- shz _ _ ?P ?len =>
                 let A := eval vm_compute in (shadow_of P) in
                 let n0 := eval vm_compute in (Z.of_nat (Nat.pred (nshz P len))) in
                 let r := eval vm_compute in (lit_at (shadow_of (P + len - 1))) in
                 let e := eval vm_compute in (if r =? 0 then 1 else 0) in
                 let oz := eval vm_compute in
                     (List.find (fun f => match f with
                                          | MZeroC (ZLit b) k => (b <=? A) && (A + n0 + e <=? b + k)
                                          | _ => false
                                          end) asan_mem_facts) in
                 lazymatch r with
                 | 0 => lazymatch oz with
                        | Some (MZeroC (ZLit ?b) ?k) => apply (SZ P len b k); vm_compute; reflexivity
                        end
                 | _ => lazymatch oz with
                        | Some (MZeroC (ZLit ?b) ?k) => apply (SC P len b k r); vm_compute; reflexivity
                        | _ => apply (SC P len 0 0 r); vm_compute; reflexivity
                        end
                 end
               end]
      |]).
    do 40 (apply Forall_cons;
      [cbn [fst snd];
       first [left; unfold GlobShzA.relro_globA; lia
             | right;
               lazymatch goal with |- shz _ _ ?P ?len =>
                 let A := eval vm_compute in (shadow_of P) in
                 let n0 := eval vm_compute in (Z.of_nat (Nat.pred (nshz P len))) in
                 let r := eval vm_compute in (lit_at (shadow_of (P + len - 1))) in
                 let e := eval vm_compute in (if r =? 0 then 1 else 0) in
                 let oz := eval vm_compute in
                     (List.find (fun f => match f with
                                          | MZeroC (ZLit b) k => (b <=? A) && (A + n0 + e <=? b + k)
                                          | _ => false
                                          end) asan_mem_facts) in
                 lazymatch r with
                 | 0 => lazymatch oz with
                        | Some (MZeroC (ZLit ?b) ?k) => apply (SZ P len b k); vm_compute; reflexivity
                        end
                 | _ => lazymatch oz with
                        | Some (MZeroC (ZLit ?b) ?k) => apply (SC P len b k r); vm_compute; reflexivity
                        | _ => apply (SC P len 0 0 r); vm_compute; reflexivity
                        end
                 end
               end]
      |]).
    repeat (apply Forall_cons;
      [cbn [fst snd];
       first [left; unfold GlobShzA.relro_globA; lia
             | right;
               lazymatch goal with |- shz _ _ ?P ?len =>
                 let A := eval vm_compute in (shadow_of P) in
                 let n0 := eval vm_compute in (Z.of_nat (Nat.pred (nshz P len))) in
                 let r := eval vm_compute in (lit_at (shadow_of (P + len - 1))) in
                 let e := eval vm_compute in (if r =? 0 then 1 else 0) in
                 let oz := eval vm_compute in
                     (List.find (fun f => match f with
                                          | MZeroC (ZLit b) k => (b <=? A) && (A + n0 + e <=? b + k)
                                          | _ => false
                                          end) asan_mem_facts) in
                 lazymatch r with
                 | 0 => lazymatch oz with
                        | Some (MZeroC (ZLit ?b) ?k) => apply (SZ P len b k); vm_compute; reflexivity
                        end
                 | _ => lazymatch oz with
                        | Some (MZeroC (ZLit ?b) ?k) => apply (SC P len b k r); vm_compute; reflexivity
                        | _ => apply (SC P len 0 0 r); vm_compute; reflexivity
                        end
                 end
               end]
      |]).
    apply Forall_nil.
  Qed.

  Lemma j_gsh_top : GlobShzTopA.glob_shzTopA m.
  Proof.
    unfold GlobShzTopA.glob_shzTopA. split; [exact j_gsh_tab|].
    split; [exact (j_amp_gshS en inp w V m mo J) | exact (j_amp_dslw en inp w V m mo J)].
  Qed.
End JGSH.
