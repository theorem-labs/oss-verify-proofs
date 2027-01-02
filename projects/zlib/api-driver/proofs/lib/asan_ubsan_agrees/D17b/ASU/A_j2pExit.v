From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem Cells Step Frame Arr InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ExitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require UnregA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pStk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pShd. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pImg2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pKb.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require A_j2pShz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_A_j2pExit () := KReplay.lz_vm "##//K47Corelib4Init5Logic2eq01I!s@19Datatypes4bool00K!sFA!sf3!t$,0C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b3ASU9A_j2pExit=udescs_img_ok!tb,7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3C!sK+5Lists7ListDef6firstn!v~=prod00I!uB?!wD=3nat!u</!sE71C<!wH_4DUAU3Tr22Sp6UnregA8UDESCS_AC56Stdlib6ZArith6BinInt1Z3add!sC=mul!sC<6of_nat!vm;5skipn".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Lemma ro_rw_cells : forall m A bs, bytes_at asegs m A bs ->
  forallb (fun i => img_wr (A + Z.of_nat i)) (seq 0 (length bs)) = true -> rw_cells asegs m A [CB (length bs) bs].
Proof.
  intros m A bs HB HW. pose proof HB as (B0 & B1 & B2). split; [split|].
  - cbn. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact HB.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|]. intros i Hi.
    rewrite forallb_forall in HW. specialize (HW (Z.to_nat i) ltac:(apply in_seq; lia)).
    replace (A + Z.of_nat (Z.to_nat i)) with (A + i) in HW by lia.
    unfold img_wr in HW. unfold wview in HW |- *.
    destruct (m (wa (A + i))) as [b|]; [discriminate|].
    destruct (find_segment _ _ 1) as [seg|]; [|discriminate].
    match goal with |- ?t <> None => destruct t end; [discriminate | discriminate HW].
Qed.

Definition udesc_cells (G : Z) (g : Z * Z * Z * Z) : list cell :=
  let '(beg, size, szr, odr) := g in
  [C8 (Z_to_bv 64 beg); C8 (Z_to_bv 64 size); C8 (Z_to_bv 64 szr); CB 32 (kbytes (G + 24) 32); C8 (Z_to_bv 64 odr)].
Fixpoint udescs_ok (G : Z) (gs : list (Z * Z * Z * Z)) : bool :=
  match gs with
  | [] => true
  | g :: gs' => kbytes_ok G (cells_bytes (udesc_cells G g)) && (0 <=? G) && (G + 64 <=? 2 ^ 64) && udescs_ok (G + 64) gs'
  end.

(** the descriptors from the image: one cover check and the image bytes per descriptor, the name field as the image holds it *)
Definition udesc_img_cells (G : Z) (g : Z * Z * Z * Z) : list cell :=
  let '(beg, size, szr, odr) := g in
  [C8 (Z_to_bv 64 beg); C8 (Z_to_bv 64 size); C8 (Z_to_bv 64 szr); CB 32 (img_bytes (G + 24) 32); C8 (Z_to_bv 64 odr)].
Fixpoint udescs_img_ok (G : Z) (gs : list (Z * Z * Z * Z)) : bool :=
  match gs with
  | [] => true
  | g :: gs' => existsb (mimg_covers G (G + 64)) asan_mem_facts && rw_bytes_b asegs G (cells_bytes (udesc_img_cells G g))
                && (0 <=? G) && (G + 64 <=? 2 ^ 64) && udescs_img_ok (G + 64) gs'
  end.

Lemma udesc_img_len : forall G g, length (cells_bytes (udesc_img_cells G g)) = 64%nat.
Proof.
  intros G [[[b s] z] o]. cbn [udesc_img_cells cells_bytes cbytes].
  rewrite !length_app, img_bytes_length, !length_le8. reflexivity.
Qed.

Lemma udescs_app : forall m G l1 l2, UnregA.udescsA m G l1 -> UnregA.udescsA m (G + 64 * Z.of_nat (length l1)) l2 ->
  UnregA.udescsA m G (l1 ++ l2).
Proof.
  intros m G l1. revert G. induction l1 as [|[[[b s] z] o] l1 IH]; intros G l2 H1 H2.
  - cbn [app]. assert (E : G + 64 * Z.of_nat (length (@nil (Z * Z * Z * Z))) = G) by (cbn [length Z.of_nat]; lia).
    rewrite E in H2. exact H2.
  - cbn [app UnregA.udescsA] in H1 |- *. destruct H1 as [Hc H1]. split; [exact Hc|]. apply IH; [exact H1|].
    replace (G + 64 + 64 * Z.of_nat (length l1)) with (G + 64 * Z.of_nat (length ((b, s, z, o) :: l1)))
      by (cbn [length]; lia).
    exact H2.
Qed.

Lemma udescs_chunk : forall m G k l, (k <= length l)%nat -> UnregA.udescsA m G (firstn k l) ->
  UnregA.udescsA m (G + 64 * Z.of_nat k) (skipn k l) -> UnregA.udescsA m G l.
Proof.
  intros m G k l Hk H1 H2. rewrite <- (firstn_skipn k l). apply udescs_app; [exact H1|].
  rewrite length_firstn, Nat.min_l by exact Hk. exact H2.
Qed.

(** the 171 descriptors in four closed checks (each its own Qed) *)
Lemma udescs_c0 : udescs_img_ok AddrAU.sec_asan_globals_lo (firstn 43 UnregA.UDESCS_A) = true.
Proof. ltac2:(KReplay.run1z (kr_t_A_j2pExit ()) [] "##'~p%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg003>g003\S12Q!s%'g004AS13!s7'3Q!s20!s//!s+&g004fO1!s$Ig005Kg005jS14Q!s%$g006JS15Q15O2!s',g006hS16Q!s%~!s%Eg007G!uME!s$Wg007fO3O2Q11O3do").
Qed.
Lemma udescs_c1 : udescs_img_ok (AddrAU.sec_asan_globals_lo + 64 * Z.of_nat 43) (firstn 43 (skipn 43 UnregA.UDESCS_A)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma udescs_c2 : udescs_img_ok (AddrAU.sec_asan_globals_lo + 64 * Z.of_nat 43 + 64 * Z.of_nat 43)
                    (firstn 43 (skipn 43 (skipn 43 UnregA.UDESCS_A))) = true.
Proof. ltac2:(KReplay.run1z (kr_t_A_j2pExit ()) [] "##,Ap%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg009@S12Q12g003>S13g003\S14Q!s%'g004AS15!s7'5Q!s20!s//!s+&g004fS16O1!s$Ig009]Q13Q!tD-!s%'6!sQ4::g006hS17Q!s%~!s%Eg007GO1!s$wS18O1O2S19O2Q19!w{$5Kg005jS1:Q!s%$g006JS1;Q1;O2!s',S1<Q18g00:ZS1=Q!s4$Q!s/'g007fO3!s$$2Q11O3do").
Qed.
Lemma udescs_c3 : udescs_img_ok (AddrAU.sec_asan_globals_lo + 64 * Z.of_nat 43 + 64 * Z.of_nat 43 + 64 * Z.of_nat 43)
                    (skipn 43 (skipn 43 (skipn 43 UnregA.UDESCS_A))) = true.
Proof. vm_compute. reflexivity. Qed.

Section JX.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.

  Ltac jk' := jk en inp w V m mo J.
  Ltac jconj := repeat (match goal with |- _ /\ _ => split end).

  Lemma j_tid : rw_cells psegs m ExitA.EX_TID [C4 (Z_to_bv 64 (V 44%nat))].
  Proof using J. exact (j_find en inp w V m mo J (MCell (ZLit ExitA.EX_TID) 4 (ZV 44)) ltac:(vm_compute; reflexivity)). Qed.

  Lemma j_guard : rw_cells psegs m ssp_guard [C8 (Z_to_bv 64 (V 45%nat))].
  Proof using J.
    pose proof (j_find en inp w V m mo J (MRo (ZLit ssp_guard) 8 (ZV 45)) ltac:(vm_compute; reflexivity)) as H.
    cbn [mfact_ok zv] in H.
    apply (rw_cells_recast asegs m _ [CB 8 (word_to_le_bytes 8 (Z_to_bv 64 (V 45%nat)))]).
    - change 8%nat with (length (word_to_le_bytes 8 (Z_to_bv 64 (V 45%nat)))) at 1.
      apply ro_rw_cells; [exact H | vm_compute; reflexivity].
    - cbn; repeat split; exact I.
    - reflexivity.
    - reflexivity.
  Qed.

  Lemma j_exit_cells : 0 < V 44%nat < 2 ^ 31 -> ExitA.exit_cellsA m.
  Proof using J.
    intros T. unfold ExitA.exit_cellsA, ExitA.atx_cellsA. jconj.
    all: lazymatch goal with
         | |- exists t, 0 < t < _ /\ _ => exists (V 44%nat); split; [exact T | exact j_tid]
         | |- stderr_file _ => exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StderrW0A.stderr_wfile0A_file _ (j_amp_stderr en inp w V m mo J))
         | |- exists _ : word, rw_cells _ _ ?A _ =>
             first [ exists (Z_to_bv 64 (V 45%nat)); exact j_guard
                   | exists (Z_to_bv 64 (kval A 8)); jk' ]
         | |- _ => unfold ExitA.stdin_cellsA; jk'
         end.
  Qed.

  Lemma j_udescs : forall gs G, udescs_ok G gs = true -> UnregA.udescsA m G gs.
  Proof using J.
    induction gs as [|[[[beg size] szr] odr] gs IH]; intros G H; [exact I|].
    cbn [udescs_ok] in H. apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3].
    apply andb_prop in H as [H1 H2]. apply Z.leb_le in H2. apply Z.leb_le in H3.
    split; [|exact (IH _ H4)].
    exists (kbytes (G + 24) 32).
    apply (j_kcells en inp w V m mo J); [ | | exact H1 | exact H2 | ].
    - cbn. repeat split; try exact I; try (rewrite kbytes_length; reflexivity).
    - cbn [cells_bytes cbytes cells_size csize]. rewrite !length_app, !kbytes_length.
      rewrite !length_le8. reflexivity.
    - cbn [cells_bytes cbytes]. rewrite !length_app, !kbytes_length, !length_le8. cbn. lia.
  Qed.

  Lemma j_udescs_img : forall gs G, udescs_img_ok G gs = true -> UnregA.udescsA m G gs.
  Proof using J.
    induction gs as [|[[[beg size] szr] odr] gs IH]; intros G H; [exact I|].
    cbn [udescs_img_ok] in H. apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3].
    apply andb_prop in H as [H H2]. apply andb_prop in H as [H1 HB]. apply Z.leb_le in H2. apply Z.leb_le in H3.
    split; [|exact (IH _ H4)].
    exists (img_bytes (G + 24) 32).
    pose proof (udesc_img_len G (beg, size, szr, odr)) as LEN. cbn [udesc_img_cells] in LEN.
    apply (j_img_cells en inp w V m mo J).
    - rewrite LEN. exact H1.
    - exact HB.
    - cbn [cells_wf cell_wf]. repeat split; try exact I; try apply img_bytes_length.
    - cbn [cells_size csize]. rewrite LEN. reflexivity.
    - exact H2.
    - rewrite LEN. exact H3.
  Qed.

  Lemma j_upre : UnregA.UPRE_A m.
  Proof using J.
    unfold UnregA.UPRE_A. jconj.
    all: lazymatch goal with
         | |- UnregA.udescsA _ _ _ =>
             (* the 171 descriptors as the four closed chunk checks udescs_c0 .. c3 *)
             apply (udescs_chunk m _ 43); [rewrite UnregA.UDESCS_A_len; lia | exact (j_udescs_img _ _ udescs_c0) |];
             apply (udescs_chunk m _ 43); [rewrite length_skipn, UnregA.UDESCS_A_len; lia | exact (j_udescs_img _ _ udescs_c1) |];
             apply (udescs_chunk m _ 43); [rewrite !length_skipn, UnregA.UDESCS_A_len; lia | exact (j_udescs_img _ _ udescs_c2) |];
             exact (j_udescs_img _ _ udescs_c3)
         | |- exists _ : byte, rw_cells _ _ ?A _ =>
             let z := eval vm_compute in (kval A 1) in exists (Z_to_bv 8 z); jk'
         | |- wr_at _ _ ?A ?k => apply (A_j2pShz.j_wr en inp w V m mo J); [vm_compute; reflexivity | lia]
         | |- _ => jk'
         end.
  Qed.
End JX.
