(* The image cells of A_mainStmt's precondition that the runtime and main read at main's entry: rt_cellsA (the shadow
   base, the use-after-return flag and its .got slot, __asan_memcpy / __asan_memset's cells, the layout's cells),
            's cells (all zero), the stderr GOT slot and FILE pointer, and the stack-protector cells (the .got slot of
   __stack_chk_guard, and the guard = the start-up's V 45). All from the image or literal start-up facts (A_j2pKb
   readers); both start-up worlds agree. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import MainExport MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem Cells Step Frame Arr InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg ABase F_syscalls.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA ShadowA StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mainStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pBase A_j2pStk A_j2pImg A_j2pKb A_j2pExit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_A_j2pRt () := KReplay.lz_vm "##-SK47Corelib4Init5Logic2eq01I!s@19Datatypes4bool00K!sFA!sf3!t$,0C<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr22Sp7A_j2pKb9kbytes_okC56Stdlib6ZArith6BinInt1Z3addC:!t@]5DAImg8PAEF_EXT!t6<6of_natC!um13Nat3mul!vL<3nat02!sEA1!s{,5Lists7ListDef6repeatI45stdpp9bitvector;definitions2bv!wt/7Numbers7BinNums1N!tM/!sD38positive!sKI3C!tY@7Z_to_bv!t\>Z01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

(** speed (proof only): a zero block's kbytes_ok, from chunks of 256 bytes, each checked by its own vm_compute *)
Lemma kbytes_ok_zero_cat : forall A n1 n2,
  kbytes_ok A (repeat (Z_to_bv 8 0) n1) = true -> kbytes_ok (A + Z.of_nat n1) (repeat (Z_to_bv 8 0) n2) = true ->
  kbytes_ok A (repeat (Z_to_bv 8 0) (n1 + n2)) = true.
Proof.
  intros A n1 n2 H1 H2. unfold kbytes_ok in *. rewrite repeat_length in *. rewrite forallb_forall in *.
  intros i Hi. apply in_seq in Hi. destruct (Nat.lt_ge_cases i n1) as [L|L].
  - specialize (H1 i ltac:(apply in_seq; lia)). rewrite nth_repeat in H1 |- *. exact H1.
  - specialize (H2 (i - n1)%nat ltac:(apply in_seq; lia)). rewrite nth_repeat in H2 |- *.
    replace (A + Z.of_nat n1 + Z.of_nat (i - n1)) with (A + Z.of_nat i) in H2 by lia. exact H2.
Qed.
Lemma kbytes_ok_zero_chunks : forall c n A,
  (forall j, (j < n)%nat -> kbytes_ok (A + Z.of_nat (c * j)) (repeat (Z_to_bv 8 0) c) = true) ->
  kbytes_ok A (repeat (Z_to_bv 8 0) (c * n)) = true.
Proof.
  intros c n. induction n as [|n IH]; intros A H.
  - rewrite Nat.mul_0_r. reflexivity.
  - replace (c * S n)%nat with (c * n + c)%nat by lia. apply kbytes_ok_zero_cat.
    + apply IH. intros j Hj. exact (H j ltac:(lia)).
    + exact (H n ltac:(lia)).
Qed.
Lemma aef_k0 : kbytes_ok (PAEF_EXT + Z.of_nat (256 * 0)) (repeat (Z_to_bv 8 0) 256) = true.
Proof. ltac2:(KReplay.run1z (kr_t_A_j2pRt ()) [] "##7Gp%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg0039g003Vg004ag005Ag005XS12Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Gg0067S13O1!s$~!s$~!s$~!s$~!s$~!s$ZS14Q13O2O!#68$6Vg0075g007Xg0086S15Q!s%$g008[!s\,6O1g009@Q16g009fO2Q14O3O2Q11O3do").
Qed.
Lemma aef_k1 : kbytes_ok (PAEF_EXT + Z.of_nat (256 * 1)) (repeat (Z_to_bv 8 0) 256) = true.
Proof. ltac2:(KReplay.run1z (kr_t_A_j2pRt ()) [] "##7Lp%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg0039g003Vg004ag005Ag005XS12Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Gg0067S13O1!s$~!s$~!s$~!s$~!s$~!s$ZS14!y#$3O1O2O!#6=$6Vg0075g007Xg0086S15Q!s%$g008[!sa,6O1g009@Q16g009fO2Q14O3O2Q11O3do").
Qed.
Lemma aef_k2 : kbytes_ok (PAEF_EXT + Z.of_nat (256 * 2)) (repeat (Z_to_bv 8 0) 256) = true.
Proof. ltac2:(KReplay.run1z (kr_t_A_j2pRt ()) [] "##7Gp%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg0039g003Vg004ag005Ag005XS12Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Gg0067O1O1S13O1!s$~!s$~!s$~!s$~!s$~!s$VS14Q13O2O!#68$6Vg0075g007Xg0086S15Q!s%$g008[!s\,6O1g009@Q16g009fO2Q14O3O2Q11O3do").
Qed.
Lemma aef_k3 : kbytes_ok (PAEF_EXT + Z.of_nat (256 * 3)) (repeat (Z_to_bv 8 0) 256) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma aef_k4 : kbytes_ok (PAEF_EXT + Z.of_nat (256 * 4)) (repeat (Z_to_bv 8 0) 256) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma aef_k5 : kbytes_ok (PAEF_EXT + Z.of_nat (256 * 5)) (repeat (Z_to_bv 8 0) 256) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma aef_k6 : kbytes_ok (PAEF_EXT + Z.of_nat (256 * 6)) (repeat (Z_to_bv 8 0) 256) = true.
Proof. ltac2:(KReplay.run1z (kr_t_A_j2pRt ()) [] "##7Gp%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg0039g003Vg004ag005Ag005XS12Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Gg0067O1!s$,S13!s5/!s$~!s$~!s$~!s$~!s$~!s$DS14Q13O2O!#68$6Vg0075g007Xg0086S15Q!s%$g008[!s\,6O1g009@Q16g009fO2Q14O3O2Q11O3do").
Qed.
Lemma aef_k7 : kbytes_ok (PAEF_EXT + Z.of_nat (256 * 7)) (repeat (Z_to_bv 8 0) 256) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma aef_k8 : kbytes_ok (PAEF_EXT + Z.of_nat (256 * 8)) (repeat (Z_to_bv 8 0) 256) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma aef_k9 : kbytes_ok (PAEF_EXT + Z.of_nat (256 * 9)) (repeat (Z_to_bv 8 0) 256) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma aef_k10 : kbytes_ok (PAEF_EXT + Z.of_nat (256 * 10)) (repeat (Z_to_bv 8 0) 256) = true.
Proof. ltac2:(KReplay.run1z (kr_t_A_j2pRt ()) [] "##7Gp%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg0039g003Vg004ag005Ag005XS12Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Gg0067O1!s$5S13!s=7!s$~!s$~!s$~!s$~!s$~!s$4S14Q13O2O!#68$6Vg0075g007Xg0086S15Q!s%$g008[!s\,6O1g009@Q16g009fO2Q14O3O2Q11O3do").
Qed.
Lemma aef_k11 : kbytes_ok (PAEF_EXT + Z.of_nat (256 * 11)) (repeat (Z_to_bv 8 0) 256) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma aef_k12 : kbytes_ok (PAEF_EXT + Z.of_nat (256 * 12)) (repeat (Z_to_bv 8 0) 256) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma aef_k13 : kbytes_ok (PAEF_EXT + Z.of_nat (256 * 13)) (repeat (Z_to_bv 8 0) 256) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma aef_k14 : kbytes_ok (PAEF_EXT + Z.of_nat (256 * 14)) (repeat (Z_to_bv 8 0) 256) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma aef_k15 : kbytes_ok (PAEF_EXT + Z.of_nat (256 * 15)) (repeat (Z_to_bv 8 0) 256) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma aef_ext_zero : kbytes_ok PAEF_EXT (repeat (Z_to_bv 8 0) 4096) = true.
Proof.
  change 4096%nat with (256 * 16)%nat. apply kbytes_ok_zero_chunks. intros j Hj.
  destruct j as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|j]]]]]]]]]]]]]]]]; [exact aef_k0 | exact aef_k1 | exact aef_k2 | exact aef_k3 | exact aef_k4 | exact aef_k5 | exact aef_k6 | exact aef_k7 | exact aef_k8 | exact aef_k9 | exact aef_k10 | exact aef_k11 | exact aef_k12 | exact aef_k13 | exact aef_k14 | exact aef_k15 | lia].
Qed.

Section JRT.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.

  Ltac jconj := repeat (match goal with |- _ /\ _ => split end).
  Ltac ja := jauto en inp w V m mo J.

  (** a read-only cell (MemRel.cell, an n-byte read) whose bytes the readers know *)
  Lemma j_cell : forall a n v, rbytes_ok a (Z_to_le_bytes n v) = true -> length (Z_to_le_bytes n v) = n ->
    0 <= a -> a + Z.of_nat n <= 2 ^ 64 -> MemRel.cell asegs m a n v.
  Proof.
    intros a n v HB HL H0 H1. unfold MemRel.cell.
    pose proof (j_rbytes en inp w V m mo J a (Z_to_le_bytes n v) HB H0 ltac:(rewrite HL; lia)) as B.
    pose proof (bytes_at_rdn asegs m a _ 0 n B ltac:(lia)) as R.
    change (Z.of_nat 0) with 0 in R. rewrite Z.add_0_r in R. cbn [skipn] in R.
    assert (E : firstn n (Z_to_le_bytes n v) = Z_to_le_bytes n v) by (rewrite <- HL at 1; apply firstn_all).
    rewrite E in R. exact R.
  Qed.
  Ltac jcl := apply j_cell; [vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; intro; discriminate
                            | vm_compute; intro; discriminate].

  Lemma j_rt_cells : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA, shbase_ok, uar_on,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_asan_mem, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_layoutA.
    jconj; first [ja | jcl].
  Qed.

  Lemma j_amp_aefI : A_mainStmt.aef_cellsIA m.
  Proof.
    unfold A_mainStmt.aef_cellsIA. split; [ja|]. split; [ja|].
    (*         j_kcells' side goals one sentence each, last goal first *)
    apply (j_kcells en inp w V m mo J).
    5: (cbn [cells_bytes cbytes]; rewrite app_nil_r, repeat_length; vm_compute; intro; discriminate).
    4: (vm_compute; intro; discriminate).
    3: (cbn [cells_bytes cbytes]; rewrite app_nil_r; exact aef_ext_zero).
    2: (cbn [cells_size csize cells_bytes cbytes]; rewrite app_nil_r, repeat_length; reflexivity).
    1: (cbn [cells_wf cell_wf]; split; [apply repeat_length | exact I]).
  Qed.

  Lemma j_amp_egot : rw_cells psegs m AddrA.a_main_1 [C8 (Z_to_bv 64 AddrA.d_stderr)]
                     /\ rw_cells psegs m AddrA.d_stderr [C8 (Z_to_bv 64 RSTDERR)].
  Proof. split; ja. Qed.

  Lemma j_amp_ssp : exists canary, rw_cells psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.got_ssp
                                     [C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.ssp_guard)]
                                   /\ rw_cells psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.ssp_guard [C8 canary].
  Proof.
    exists (Z_to_bv 64 (V 45%nat)). split; [ja|]. exact (j_guard en inp w V m mo J).
  Qed.
End JRT.
