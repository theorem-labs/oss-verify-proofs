(* reloc14 c06e122344186360e27dec86916da81c *)
(*         (r0           ): the string strm->msg points at after ERR_MSG(Z_MEM_ERROR), in note_msg's site form
   (A_notemsgS.msg_strA). z_errmsg[2 - Z_MEM_ERROR] holds [a1115], where .rodata has "insufficient memory"; memory never
   holds a byte at a read-only address (mem_inv), so every memory reads the image's bytes there. For any arm that ends a
   failed call in note_msg with that message (arm 3 after deflateInit2_'s Z_MEM_ERROR). *)
(*                     (claim              ; r2 ASan pin         ):         D17b/DUA/Sp/A_zmsgA through relabel_a1 +
   repath_a1 (no           pass); by hand: the 11-15 string address (zutil.c's .str.6, which r2's four .str.6 symbols left
   unmapped) is AddrA.d_zutil____str__6 (11 places). The proof's vm_compute reads check it against the r2 image: z_errmsg's
   Z_MEM_ERROR entry holds that address, and its 20 bytes are "insufficient memory" and the NUL. No other change. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import PropExec Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_notemsgS.
Import ListNotations.
Open Scope Z_scope.

(** a read of read-only bytes sees the image, whatever the memory holds *)
Lemma rdn_rom_memA : forall m P n, mem_inv psegs m ->
  (forall i, (i < n)%nat -> ro_addr psegs (wa (P + Z.of_nat i)) = true) ->
  rdn psegs m (wa P) n = rdn psegs (fun _ => None) (wa P) n.
Proof.
  intros m P n MI. revert P. induction n as [|n IH]; intros P RO; [reflexivity|].
  rewrite (rdn_unfold psegs m (wa P) (S n)), (rdn_unfold psegs (fun _ => None) (wa P) (S n)). cbv beta iota.
  assert (E : mrd psegs m (wa P) = mrd psegs (fun _ => None) (wa P)).
  { unfold mrd. destruct (m (wa P)) as [b|] eqn:Em; [| reflexivity].
    exfalso. pose proof (MI _ _ Em) as R. pose proof (RO 0%nat ltac:(lia)) as R0.
    rewrite Z.add_0_r in R0. rewrite R0 in R. discriminate. }
  rewrite E, wa_succ, (IH (P + 1)); [reflexivity|].
  intros i Hi. replace (P + 1 + Z.of_nat i) with (P + Z.of_nat (S i)) by lia. apply RO. lia.
Qed.

(** byte lists are equal when their values are (the bytes' well-formedness proofs need not be) *)
Lemma bytes_eq_unsignedA : forall l1 l2 : list byte, map bv_unsigned l1 = map bv_unsigned l2 -> l1 = l2.
Proof.
  induction l1 as [|x l1 IH]; intros [|y l2] H; cbn in H; try discriminate; [reflexivity|].
  injection H as H1 H2. f_equal; [apply bv_eq; exact H1| exact (IH l2 H2)].
Qed.

(** z_errmsg's Z_MEM_ERROR entry: the pointer [a1115] and the string it reads, at every memory; the string's shadow
    and its window are the memory's (the instance's global shadow), so they are premises *)
Lemma zmsg_memerrA : forall m ma, mem_inv psegs m ->
  MemRel.cell Segs6a.s6a_segs (fun _ => None) (AddrA.d_z_errmsg + 8 * (2 - ZIface.Z_MEM_ERROR)) 8 ma ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.shz psegs m AddrA.d_zutil____str__6 20 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m AddrA.d_zutil____str__6 20 ->
  ma mod 2^64 = AddrA.d_zutil____str__6
  /\ A_notemsgS.msg_strA m AddrA.d_zutil____str__6 (ZApiMisc.zmsg (ZIface.MSG_ERR ZIface.Z_MEM_ERROR)).
Proof.
  intros m ma MI C SHZ AW.
  assert (ZL : Prelim.zlength (ZApiMisc.zmsg (ZIface.MSG_ERR ZIface.Z_MEM_ERROR)) = 19) by (vm_compute; reflexivity).
  split.
  - unfold MemRel.cell in C. change Segs6a.s6a_segs with psegs in C.
    assert (R : option_map bytes_le_to_Z
                  (rdn psegs (fun _ => None) (SymEx2Expr.zw (AddrA.d_z_errmsg + 8 * (2 - ZIface.Z_MEM_ERROR))) 8)
                = Some AddrA.d_zutil____str__6) by (vm_compute; reflexivity).
    rewrite <- (Z_to_le_bytes_mod 8 ma 64) in C by lia.
    apply (f_equal (option_map bytes_le_to_Z)) in C. rewrite R in C.
    assert (C' : AddrA.d_zutil____str__6 = bytes_le_to_Z (Z_to_le_bytes 8 (ma mod 2^64)))
      by exact (f_equal (fun o => match o with Some z => z | None => 0 end) C).
    rewrite bytes_le_to_Z_to_le_bytes in C' by (apply Z.mod_pos_bound; lia).
    change (8 * Z.of_nat 8) with 64 in C'. rewrite Z.mod_mod in C' by lia. lia.
  - unfold A_notemsgS.msg_strA.
    exists [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0].
    split.
    { change (Z_to_bv 64 AddrA.d_zutil____str__6) with (wa AddrA.d_zutil____str__6).
      change (length (ZApiMisc.zmsg (ZIface.MSG_ERR ZIface.Z_MEM_ERROR)) + S (length [Z_to_bv 8 0; Z_to_bv 8 0;
                Z_to_bv 8 0; Z_to_bv 8 0]))%nat with 24%nat.
      rewrite rdn_rom_memA; [| exact MI|].
      { assert (RD : option_map (map bv_unsigned) (rdn psegs (fun _ => None) (wa AddrA.d_zutil____str__6) 24)
                     = Some (map bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Stdio.to_bytes (ZApiMisc.zmsg (ZIface.MSG_ERR ZIface.Z_MEM_ERROR))
                                              ++ Z_to_bv 8 0 :: [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0])))
          by (vm_compute; reflexivity).
        destruct (rdn psegs (fun _ => None) (wa AddrA.d_zutil____str__6) 24) as [l|]; [| discriminate RD].
        cbn [option_map] in RD. injection RD as RD. f_equal. apply bytes_eq_unsignedA. exact RD. }
      intros i Hi.
      assert (ALL : List.forallb (fun i => ro_addr psegs (wa (AddrA.d_zutil____str__6 + Z.of_nat i))) (List.seq 0 24) = true)
        by (vm_compute; reflexivity).
      rewrite List.forallb_forall in ALL. apply ALL. apply List.in_seq. lia. }
    split.
    { intros H. vm_compute in H. repeat (destruct H as [H|H]; [discriminate H|]). exact H. }
    split; [vm_compute; discriminate|].
    split.
    { apply List.Forall_forall. intros x Hx. vm_compute in Hx.
      repeat (destruct Hx as [<-|Hx]; [lia|]). destruct Hx. }
    rewrite ZL. cbn [length Z.of_nat Pos.of_succ_nat]. change (19 + 1) with 20.
    split; [lia|]. split; [lia|]. split; [exact SHZ| exact AW].
Qed.
