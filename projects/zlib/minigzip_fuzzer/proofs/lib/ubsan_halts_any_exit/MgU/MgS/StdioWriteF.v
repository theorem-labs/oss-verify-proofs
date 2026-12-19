(** * MgS.StdioWriteF —         (minigzip S2, 2026-11-03): musl's __stdio_write (0x280f8) on a fopen'd write
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
    FILE, against [GzStdioMg.mg_wvF].

    The same code as stdout's and stderr's ([P.F_stdio_write], fd 1 / 2 through [NWritev]); here the fd is a
    file's (>= 3), the node is [NWritevF], and the model admits only lps's answer, the whole vector
    ([GzStdioMg.writev_resW]), so the walk follows one writev and the success exit: wend = buf + 1024,
    wpos = wbase = buf, a0 = the count asked.  A FILE with nothing buffered skips the empty first vector
    (iovcnt 1, at sp + 24), as [iov_start] does. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac ITree Nodes Decode SysStep MonadX Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Startup_glue.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Stdio_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_stdio_write.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgS Require Import MKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FileCells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation usegs := ImageU.usegs.
Notation mem := (word -> option byte).

Definition WVF_DEPTH : Z := 112.

Lemma bytes_of_to_bytes : forall l, bytes_of l = to_bytes l.
Proof. reflexivity. Qed.

Section WithCeiling.
Context {CE__ : Ceiling}.

Definition stdio_writeF_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (Fp : Z) (flags : word) (fd : Z) (mode : word) (lk lbf : Z) (l lo : Z) (canary : word) (m : mem) (st : GSt)
    : unit -> GSt -> machine_state -> Prop :=
  fun _ st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 l) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(bv_unsigned sp - WVF_DEPTH, bv_unsigned sp); (Fp + 32, Fp + 64)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ rw_cells usegs m' Fp (ffile_cells Fp flags 0 0 (Fp + 1264) (Fp + 240) (Fp + 240) fd mode lk lbf)
    /\ ssp_cells m' canary
    /\ gs_p st' = gs_p st.

Section StdioWriteFProof.
  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
            (m0 : mem) (st : GSt)
            (Fp : Z) (flags : word) (wend fd : Z) (mode : word) (lk lbf : Z)
            (buf s : list Z) (S lo : Z) (canary : word).
  Notation usp := (bv_unsigned sp).
  Notation l := (zlength s).
  Notation B := (Fp + 240).
  Notation POST := (stdio_writeF_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp flags fd mode lk lbf
                                      (zlength s) lo canary m0 st).

  Notation W := [(usp - 112, usp); (Fp + 32, Fp + 64)].
  Notation WF := [(usp - 112, usp)].

  Hypothesis FD : 3 <= fd < 2^31.
  Hypothesis LO : lo <= usp - 112.
  Hypothesis GLO : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
  Hypothesis Fp0 : 0 <= Fp.
  Hypothesis FPLO : Fp + 1264 <= lo.
  Hypothesis FSEP1 : Fp + 232 <= got_ssp \/ got_ssp + 8 <= Fp.
  Hypothesis FSEP2 : Fp + 232 <= ssp_guard \/ ssp_guard + 8 <= Fp.
  Hypothesis BUFLE : zlength buf <= 1024.
  Hypothesis LENS : zlength buf + zlength s <= 2^26.
  Hypothesis NE : 1 <= zlength buf + zlength s.
  Hypothesis S0 : 0 <= S < 2^64.
  Hypothesis Shi : S + zlength s <= 2^64.
  Hypothesis SEPS : s = [] \/ ((S + zlength s <= lo \/ usp <= S) /\ (S + zlength s <= Fp + 32 \/ Fp + 64 <= S)).
  Hypothesis BUFB0 : bytes_at usegs m0 B (to_bytes buf).
  Hypothesis SRC0 : bytes_at usegs m0 S (to_bytes s).
  Hypothesis SNIL : S = 0 \/ 0 < zlength s.
  Hypothesis SPHI : usp < 2^64.

  Definition srcF_ok (A : Z) (a : list Z) : Prop :=
    bytes_at usegs m0 A (to_bytes a) /\ (a = [] \/ A + zlength a <= lo \/ usp <= A)
    /\ A + zlength a <= UTOP.

  Lemma srcF_ok_now : forall m A a, srcF_ok A a -> munch WF m0 m -> bytes_at usegs m A (to_bytes a).
  Proof.
    intros m A a (BA & SEP & _) MU.
    pose proof (bytes_at_bound _ _ _ _ BA) as BB. rewrite length_to_bytes in BB.
    destruct SEP as [-> | SEP].
    - apply bytes_at_nil. cbn in BB. lia.
    - eapply bytes_at_transport; [exact BA | exact MU |].
      cbn [disjoint_from]. rewrite length_to_bytes. unfold zlength in SEP. split; [lia | exact I].
  Qed.

  Lemma srcF_ok_now' : forall m A a, srcF_ok A a -> munch WF m0 m ->
    bytes_at usegs m (bv_unsigned (Z_to_bv 64 A)) (to_bytes a).
  Proof.
    intros m A a OK MU. pose proof (bytes_at_bound _ _ _ _ (proj1 OK)) as BB. rewrite length_to_bytes in BB.
    destruct a as [|x a'].
    - apply bytes_at_nil. pose proof (bv_unsigned_in_range 64 (Z_to_bv 64 A)) as R. unfold bv_modulus in R. cbn in R. lia.
    - cbn [length] in BB. rewrite unsigned_lit by lia. apply srcF_ok_now; assumption.
  Qed.

  Lemma srcF_ok_buf : mem_inv usegs m0 -> buf <> [] -> srcF_ok B buf.
  Proof.
    intros MI NEb. split; [exact BUFB0 | split; [right; left; unfold zlength in *; lia|]].
    pose proof (bytes_at_below _ _ _ _ MI BUFB0 ltac:(intros E; apply NEb; destruct buf; [reflexivity| discriminate])) as T.
    rewrite length_to_bytes in T. unfold zlength. exact T.
  Qed.

  Lemma srcF_ok_s : mem_inv usegs m0 -> srcF_ok S s.
  Proof.
    intros MI. split; [exact SRC0 | split].
    - destruct SEPS as [E | [H _]]; [left; exact E | right; exact H].
    - destruct s as [|c s'] eqn:Es.
      + unfold zlength, UTOP in *. cbn [length Z.of_nat] in *. lia.
      + pose proof (bytes_at_below _ _ _ _ MI SRC0 ltac:(discriminate)) as T.
        rewrite length_to_bytes in T. unfold zlength. exact T.
  Qed.

  Lemma srcF_ok_top : forall A a, srcF_ok A a ->
    bv_unsigned (Z_to_bv 64 A) + Z.of_nat (length (to_bytes a)) <= 0x800000000000.
  Proof.
    intros A a (BA & _ & TOP). pose proof (bytes_at_bound _ _ _ _ BA) as BB.
    unfold zlength, UTOP in TOP. rewrite length_to_bytes in *. rewrite unsigned_lit by lia. lia.
  Qed.

  Definition frameF (j : list byte) (b0 l0 b1 l1 : word) : list cell :=
    [CB 8 j; C8 b0; C8 l0; C8 b1; C8 l1; C8 canary; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

  Lemma frameF_iovs2 : forall m j b0 l0 b1 l1,
    rw_cells usegs m (usp + -112) (frameF j b0 l0 b1 l1) ->
    bytes_at usegs m (usp + -104) (iovec_bytes [(b0, l0); (b1, l1)]).
  Proof.
    intros m j b0 l0 b1 l1 [[WF FB] _]. cbn [cells_wf cell_wf frameF] in WF. destruct WF as [L8 _].
    cbn [cells_bytes cbytes frameF] in FB.
    apply bytes_at_app in FB as [_ FB]. rewrite L8 in FB.
    cbn [iovec_bytes flat_map fst snd]. rewrite app_nil_r, <- app_assoc.
    replace (usp + -104) with (usp + -112 + Z.of_nat 8) by lia.
    apply bytes_at_app in FB as [FB1 FB]. apply bytes_at_app in FB as [FB2 FB].
    apply bytes_at_app in FB as [FB3 FB]. apply bytes_at_app in FB as [FB4 _].
    apply bytes_at_app; split; [exact FB1|]. apply bytes_at_app; split; [exact FB2|].
    apply bytes_at_app; split; [exact FB3| exact FB4].
  Qed.

  Lemma frameF_iovs1 : forall m j b0 l0 b1 l1,
    rw_cells usegs m (usp + -112) (frameF j b0 l0 b1 l1) ->
    bytes_at usegs m (usp + -88) (iovec_bytes [(b1, l1)]).
  Proof.
    intros m j b0 l0 b1 l1 FR. pose proof (frameF_iovs2 m j b0 l0 b1 l1 FR) as H.
    cbn [iovec_bytes flat_map fst snd] in H |- *. rewrite app_nil_r in H |- *. rewrite <- app_assoc in H.
    apply bytes_at_app in H as [_ H]. apply bytes_at_app in H as [_ H].
    rewrite !length_le8 in H. replace (usp + -104 + Z.of_nat 8 + Z.of_nat 8) with (usp + -88) in H by lia. exact H.
  Qed.

  Lemma frameF_top : forall m j b0 l0 b1 l1 (ptr k : Z),
    rw_cells usegs m (usp + -112) (frameF j b0 l0 b1 l1) -> mem_inv usegs m ->
    usp - 112 <= ptr -> 0 <= k -> ptr + k <= usp ->
    bv_unsigned (Z_to_bv 64 ptr) + k <= 0x800000000000.
  Proof.
    intros m j b0 l0 b1 l1 ptr k FR MI Hp Hk0 Hk.
    pose proof (rw_cells_below _ _ _ _ MI FR ltac:(cbn; lia)) as T. cbn [cells_size csize frameF Nat.add length] in T.
    pose proof (rw_cells_bound _ _ _ _ FR) as FB0. unfold UTOP in T.
    rewrite unsigned_lit by lia. lia.
  Qed.

  Lemma wvf_done : forall (raX t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x6 t3 t4 t5 t6 : word)
      (j : list byte) (b0 l0 b1 l1 : word) (m : mem) (st' : GSt),
    rw_cells usegs m (usp + -112) (frameF j b0 l0 b1 l1) ->
    rw_cells usegs m Fp (ffile_cells Fp flags 0 0 wend (B + zlength buf) B fd mode lk lbf) ->
    rw_cells usegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] -> rw_cells usegs m ssp_guard [C8 canary] ->
    stk usegs m lo (usp + -112) -> mem_inv usegs m -> munch W m0 m -> wmono usegs m0 m ->
    gs_p st' = gs_p st ->
    evt usegs (POST tt st')
      (MS (mkR raX (Z_to_bv 64 (usp + -112)) gp tp t0 t1 t2 (Z_to_bv 64 l) (Z_to_bv 64 Fp) a0 a1 a2 a3 a4 a5 a6 a7
               x2 x3 x4 (Z_to_bv 64 ssp_guard) x6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (symaddr (Symbols.Ubsan.s___stdio_write + 0x94)%Z)) fc None m (seg_rom usegs)).
  Proof.
    intros until st'. intros FR FC GOT GUARD ST MI MU WM HP.
    unfold frameF, ffile_cells in *. unfold got_ssp, ssp_guard in *.
    pose proof (rw_cells_bound _ _ _ _ FC) as FB. cbn [cells_size csize Nat.add length] in FB.
    do 10 step. if_false.
    do 10 step. release_frame FR ST (bv_unsigned sp).
    unfold stdio_writeF_post, ffile_cells. sys_finish.
    all: first [exact HP | split; [exact GOT | exact GUARD] | exact FC].
  Qed.

  Lemma iov_start_concat : forall (b c : list Z), zlen (concat (iov_start b c)) = zlength b + zlength c.
  Proof.
    intros b c. destruct b as [|x b']; cbn [iov_start concat]; unfold zlen, zlength;
      rewrite ?app_nil_r, ?length_app; cbn [length]; lia.
  Qed.

  Lemma iov_start_len : forall (b c : list Z), (1 <= length (iov_start b c) <= 2)%nat.
  Proof. intros b c. destruct b; cbn [iov_start length]; lia. Qed.

  Lemma stdio_writeF_main : forall (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    rw_cells usegs m0 Fp (ffile_cells Fp flags 0 0 wend (B + zlength buf) B fd mode lk lbf) ->
    stk usegs m0 lo usp -> ssp_cells m0 canary -> mem_inv usegs m0 ->
    implM usegs (mg_wvF fd buf s) st POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 Fp) (Z_to_bv 64 S) (Z_to_bv 64 l) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (symaddr Symbols.Ubsan.s___stdio_write)) fc None m0 (seg_rom usegs)).
  Proof.
    intros until t6. intros FC ST [GOT GUARD] MI.
    pose proof (srcF_ok_s MI) as OKS. pose proof (srcF_ok_buf MI) as OKB0.
    pose proof (bytes_at_bound _ _ _ _ BUFB0) as BB. rewrite length_to_bytes in BB.
    clear SRC0.
    (* the model up to its writev *)
    unfold mg_wvF. apply implM_bind_cps. unfold g_sys_writevFW. apply implM_get_cps.
    pose proof (iov_start_concat buf s) as TOT. pose proof (iov_start_len buf s) as LEN.
    replace (fd_rangeb fd && (1 <=? zlen (concat (iov_start buf s))) && (zlen (concat (iov_start buf s)) <=? 0x7ffff000)
             && Nat.leb 1 (length (iov_start buf s)) && Nat.leb (length (iov_start buf s)) 1024) with true.
    2:{ symmetry. rewrite TOT. unfold fd_rangeb.
        repeat rewrite Bool.andb_true_iff. repeat split; first [apply Z.leb_le | apply Z.ltb_lt | apply Nat.leb_le]; lia. }
    destruct (writev_resW st fd (bytes_of (concat (iov_start buf s)))) as [[r st']|] eqn:EW; [|apply implM_unr].
    pose proof (writev_resW_p _ _ _ _ _ EW) as HP.
    replace (map bytes_of (iov_start buf s)) with (map to_bytes (iov_start buf s)) by reflexivity.
    apply implM_sysk.
    unfold ffile_cells in FC. unfold got_ssp, ssp_guard in GOT, GUARD.
    pose proof (rw_cells_bound _ _ _ _ FC) as FB. cbn [cells_size csize Nat.add length] in FB.
    pose proof (munch_refl W m0) as MU. pose proof (munch_refl WF m0) as MUF. pose proof (wmono_refl usegs m0) as WM.
    unfold zlength in *.
    carve_frame 112%nat ST.
    do 12 zstep. do 13 zstep.
    assert (CASES : buf = [] \/ exists c0 buf', buf = c0 :: buf') by (destruct buf; [left; reflexivity | right; eexists; eexists; reflexivity]).
    destruct CASES as [EB | (c0 & buf' & EB)].
    -
      assert (LB0 : Z.of_nat (length buf) = 0) by (rewrite EB; reflexivity).
      clear OKB0. rewrite EB in TOT |- *. cbn [length iov_start] in *.
      replace (B + Z.of_nat 0) with B by lia. rewrite Z.lxor_nilpotent. cbn [Z.b2z Z.ltb].
      replace (B + Z.of_nat (length buf) - B) with 0 in FR by lia.
      zstep. if_refl. zstep. zstep. zstep. rewrite (sx32_small fd) by lia. zstep. zstep. zstep.
      change (Z.b2z (0 <? 0) + 1) with 1.
      step_ecall. split.
      + at_node_red; split_spine; try reflexivity.
        * lia.
        * cbn [map length]. lia.
        * cbn [map concat]. rewrite app_nil_r, length_to_bytes. unfold MAX_RW_COUNT. lia.
        * eapply (frameF_top _ _ _ _ _ _ _ _ FR MI); cbn [map length Z.of_nat Pos.of_succ_nat Pos.succ Pos.mul Z.mul]; lia.
        * exists [(Z_to_bv 64 S, Z_to_bv 64 (Z.of_nat (length s)))]. split.
          -- rewrite unsigned_lit by lia. eapply frameF_iovs1. exact FR.
          -- constructor; [|constructor]. split; [cbn [snd]; rewrite length_to_bytes; reflexivity|].
             split; [cbn [fst]; apply srcF_ok_top; exact OKS|].
             cbn [fst]. apply srcF_ok_now'; [exact OKS | exact MUF].
      + intros rsp v Hdec. apply dec_isW_Some in Hdec as [-> ->].
        apply implM_put_cps. apply implM_ret. apply evt_done.
        destruct (Z.eqb_spec r (zlen (@nil Z) + zlen s)) as [ER|NR]; [|apply implM_unr].
        apply implM_ret. unfold eff0. sys_nret.
        step. step. step. step. if_cases Hc; zify_cond Hc; [| exfalso; unfold zlen in ER; cbn [length] in ER; lia]. step.
        step. unfold zlen in ER. cbn [length Z.of_nat] in ER. rewrite ER.
        lazymatch goal with |- context [bv_eqb (Z_to_bv 64 ?x) (Z_to_bv 64 ?y)] => replace y with x by lia end.
        if_refl.
        eapply wvf_done; [exact FR | exact FC | exact GOT | exact GUARD | exact ST | exact MI | exact MU | exact WM | exact HP].
    -
      assert (NEb : buf <> []) by (rewrite EB; discriminate).
      pose proof (OKB0 NEb) as OKB. clear OKB0.
      assert (NB1 : 1 <= Z.of_nat (length buf)) by (rewrite EB; cbn [length]; lia).
      clear EB c0 buf'. rewrite (iov_start_cons buf s NEb) in TOT |- *.
      set (nb := Z.of_nat (length buf)) in *.
      try replace (B + nb - B) with nb in FR by lia.
      try replace (B + nb + - B) with nb in FR by lia.
      replace (0 <? Z.lxor (B + nb) B) with true.
      2:{ symmetry. apply Z.ltb_lt.
          assert (XNZ : Z.lxor (B + nb) B <> 0) by (intros E; apply Z.lxor_eq in E; lia).
          pose proof (Z.lxor_nonneg (B + nb) B). lia. }
      cbn [Z.b2z].
      zstep. if_cases Hb; zify_cond Hb; [exfalso; lia|].
      zstep. zstep. zstep. rewrite (sx32_small fd) by lia. zstep. zstep. zstep. zstep.
      step_ecall. split.
      + at_node_red; split_spine; try reflexivity.
        * lia.
        * cbn [map length]. lia.
        * cbn [map concat]. rewrite app_nil_r, length_app, !length_to_bytes. unfold MAX_RW_COUNT. lia.
        * eapply (frameF_top _ _ _ _ _ _ _ _ FR MI); cbn [map length Z.of_nat Pos.of_succ_nat Pos.succ Pos.mul Z.mul]; lia.
        * exists [(Z_to_bv 64 B, Z_to_bv 64 nb); (Z_to_bv 64 S, Z_to_bv 64 (Z.of_nat (length s)))]. split.
          -- rewrite unsigned_lit by lia. eapply frameF_iovs2. exact FR.
          -- constructor; [|constructor; [|constructor]].
             ++ split; [cbn [snd]; rewrite length_to_bytes; reflexivity|].
                split; [cbn [fst]; subst nb; apply srcF_ok_top; exact OKB|].
                cbn [fst]. apply srcF_ok_now'; [exact OKB | exact MUF].
             ++ split; [cbn [snd]; rewrite length_to_bytes; reflexivity|].
                split; [cbn [fst]; apply srcF_ok_top; exact OKS|].
                cbn [fst]. apply srcF_ok_now'; [exact OKS | exact MUF].
      + intros rsp v Hdec. apply dec_isW_Some in Hdec as [-> ->].
        apply implM_put_cps. apply implM_ret. apply evt_done.
        destruct (Z.eqb_spec r (zlen buf + zlen s)) as [ER|NR]; [|apply implM_unr].
        apply implM_ret. unfold eff0. sys_nret.
        step. step. step. step. if_cases Hc; zify_cond Hc; [| exfalso; unfold zlen in ER; lia]. step.
        step. unfold zlen in ER. rewrite ER.
        lazymatch goal with |- context [bv_eqb (Z_to_bv 64 ?x) (Z_to_bv 64 ?y)] => replace y with x by (subst nb; lia) end.
        if_refl.
        eapply wvf_done; [exact FR | exact FC | exact GOT | exact GUARD | exact ST | exact MI | exact MU | exact WM | exact HP].
  Qed.

End StdioWriteFProof.

Definition stdio_writeF_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : GSt)
         (Fp : Z) (flags : word) (wend fd : Z) (mode : word) (lk lbf : Z)
         (buf s : list Z) (S lo : Z) (canary : word),
    rw_cells usegs m Fp (ffile_cells Fp flags 0 0 wend (Fp + 240 + zlength buf) (Fp + 240) fd mode lk lbf) ->
    bytes_at usegs m (Fp + 240) (to_bytes buf) ->
    bytes_at usegs m S (to_bytes s) ->
    a0 = Z_to_bv 64 Fp -> a1 = Z_to_bv 64 S -> a2 = Z_to_bv 64 (zlength s) ->
    3 <= fd < 2^31 ->
    stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - WVF_DEPTH -> GLOBALS_TOP <= lo ->
    ssp_cells m canary -> mem_inv usegs m ->
    0 <= Fp -> Fp + 1264 <= lo ->
    (Fp + 232 <= got_ssp \/ got_ssp + 8 <= Fp) -> (Fp + 232 <= ssp_guard \/ ssp_guard + 8 <= Fp) ->
    zlength buf <= 1024 -> zlength buf + zlength s <= 2^26 -> 1 <= zlength buf + zlength s ->
    0 <= S < 2^64 -> S + zlength s <= 2^64 -> (S = 0 \/ 0 < zlength s) ->
    (s = [] \/ ((S + zlength s <= lo \/ bv_unsigned sp <= S) /\ (S + zlength s <= Fp + 32 \/ Fp + 64 <= S))) ->
    implM usegs (mg_wvF fd buf s) st
          (stdio_writeF_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp flags fd mode lk lbf
                             (zlength s) lo canary m st)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (symaddr Symbols.Ubsan.s___stdio_write)) fc None m (seg_rom usegs)).

Theorem stdio_writeF_proof : stdio_writeF_stmt.
Proof.
  unfold stdio_writeF_stmt. intros until canary.
  intros FC BUFB SRC -> -> -> FD ST LO GLO SSP MI Fp0 FPLO FSEP1 FSEP2 BUFLE LENS NE S0 Shi SNIL SEPS.
  pose proof (bv_unsigned_in_range 64 sp) as SPHI. unfold bv_modulus in SPHI. cbn in SPHI.
  unfold GLOBALS_TOP in GLO. unfold WVF_DEPTH in LO.
  eapply stdio_writeF_main; try eassumption; lia.
Qed.

End WithCeiling.
