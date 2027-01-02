(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit; a comment that says nothing about the proof is taken out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.SFModel
  asan_agrees_alloc_forced_only.Lib.Arr asan_agrees_alloc_forced_only.Lib.SysStep
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.FP asan_agrees_alloc_forced_only.Lib.ITree
  asan_agrees_alloc_forced_only.Lib.Nodes asan_agrees_alloc_forced_only.Lib.Decode.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Monad
  asan_agrees_alloc_forced_only.Spec.PrintfModel asan_agrees_alloc_forced_only.Spec.PrintfFormats
  asan_agrees_alloc_forced_only.Spec.Stdio.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZHarness ZHarnessD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Printf_lib F_printf_iface F_vfprintf F_vsnprintf Printf_pieces Printf_stdio_iface Printf_bridge F_fprintf Zh_pieces.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Notation usegs := Image.usegs.
Notation mem := (word -> option byte).

Definition A_FMT_err : Z := 0x102f2.

Definition harness_namesD : list (Z * list Z * list Z) :=
  [ (0x102ae, N_deflateInitD, [105; 110; 118; 97; 108; 105]);
    (0x1049d, N_deflateSetDictionary, [117; 110; 101; 120; 112; 101]);
    (0x1030b, N_deflateEndD, [105; 110; 118; 97]);
    (0x102a2, N_inflateInitD, [100; 101]);
    (0x103f9, N_inflate_dict, [105; 110; 102; 0; 98]);
    (0x10346, N_inflateEndD, [105; 110; 118; 97; 108; 105; 100]) ].
Definition harness_nameD (An : Z) (name : list Z) : Prop := exists slack, In (An, name, slack) harness_namesD.

Definition name_okb (e : Z * list Z * list Z) : bool :=
  let '(An, name, slack) := e in
  ro_bytes_b usegs An (zb (name ++ 0 :: slack)) && forallb (fun c => (0 <? c) && (c <? 256)) name
  && ((- (An + zlength name + 1)) mod 8 <=? zlength slack) && (0x10000 <=? An) && (An + zlength name + 1 + zlength slack <=? 0x2c000)
  && (zlength name <=? 24).
Lemma harness_namesD_ok : forallb name_okb harness_namesD = true.
Proof. vm_compute. reflexivity. Qed.

Section CheckErr.
  Context {St : Type}.
  Hypothesis FWE : fwritex_stderr_stmt.
  Hypothesis FLS : stdio_write_flush_stmt.

  Definition check_err_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (lo : Z) (canary : word) (m : mem) (st : St) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom usegs)
      /\ munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m m'
      /\ wmono usegs m m' /\ mem_inv usegs m'
      /\ frm0 fc'
      /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
      /\ stk usegs m' lo (bv_unsigned sp)
      /\ stderr_wfile0 m'
      /\ ssp_cells m' canary
      /\ st' = st.

  Definition check_err_stmtD : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (lo : Z) (canary : word) (An : Z) (name : list Z) (rc : Z),
      stderr_wfile0 m ->
      a0 = Z_to_bv 64 RSTDERR -> a1 = Z_to_bv 64 A_FMT_err -> a2 = Z_to_bv 64 An -> harness_nameD An name ->
      - 2^31 <= rc < 2^31 -> bv_unsigned a3 mod 2^32 = rc mod 2^32 ->
      stk usegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - FPRINTF_DEPTH) -> (GLOBALS_TOP <= lo) ->
      (bv_unsigned sp < 2^63) ->
      ssp_cells m canary -> mem_inv usegs m -> frm0 fc ->
      Monad.implM usegs (stderr_fprintf (St:=St) [msg_err name rc]) st
            (check_err_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m st)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 0x25b60) fc None m (seg_rom usegs)).

  Theorem check_err_proofD : check_err_stmtD.
  Proof using FLS FWE.
    unfold check_err_stmtD. intros until rc. intros SF Ha0 Ha1 Ha2 [slack HN] RC Ha3 ST LO GLO QHI SSP MI FRM.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.

    pose proof (proj1 (forallb_forall _ _) harness_namesD_ok _ HN) as OKB. unfold name_okb in OKB.
    rewrite !andb_true_iff in OKB. destruct OKB as (((((RB & NR) & SLK) & ALO) & AHI) & NLEN).
    apply Z.leb_le in SLK, ALO, AHI, NLEN.
    assert (NRF : Forall (fun c => 0 < c < 256) name).
    { apply Forall_forall. intros c Hc. pose proof (proj1 (forallb_forall _ _) NR c Hc) as X. apply andb_prop in X. destruct X as [X1 X2].
      apply Z.ltb_lt in X1, X2. lia. }
    pose proof (zlength_nonneg' name) as NL0. pose proof (zlength_nonneg' slack) as SL0.

    pose proof (pieces_err_concat name rc RC) as CC. pose proof (pieces_d_len rc RC) as DL.
    assert (ML : zlength (List.concat (pieces_err name rc)) <= INTERNAL_BUFSIZ).
    { unfold pieces_err. rewrite concat_app. cbn [List.concat app]. rewrite concat_app. cbn [List.concat app]. rewrite app_nil_r.
      unfold zlength in *. rewrite !length_app. cbn [Datatypes.length]. change (Datatypes.length (str " error: "%string)) with 8%nat.
      unfold INTERNAL_BUFSIZ. lia. }
    unfold Monad.implM. rewrite <- CC. rewrite <- (stderr_fprintf_concat (pieces_err name rc) st ML).

    unfold stderr_fprintf.
    eapply impl_epost_mono.
    - eapply (stderr_bridge usegs (pieces_err name rc) [] st (fun s' ms' => check_err_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m st tt s' ms')).
      + unfold pieces_err, pieces_d, OUT_MAX.
        assert (D1 : forall x, zlength (dec_digits x) <= 2^25) by (intros x; pose proof (dec_digits_zlength x); lia).
        repeat (apply Forall_cons; [ first [ change (zlength (@nil Z)) with 0; lia | lia | vm_compute; discriminate ] | ]).
        apply Forall_app. split; [| repeat constructor; vm_compute; discriminate].
        destruct (rc <? 0); [| destruct (rc =? 0)]; repeat (apply Forall_cons; [ first [ apply D1 | vm_compute; discriminate ] | ]); apply Forall_nil.
      + eapply impl_mono; [eapply (impl_tforall usegs (at_node usegs) _ _ _ _ (outsk_flush_leaves (pieces_err name rc) [] st))|].
        * pose proof (@fprintf_gen_proof St FWE FLS) as FG. unfold fprintf_gen_stmt in FG. cbv zeta in FG.
          unfold Monad.implM in FG.
          eapply FG with (fmt := FMT_err) (args := [PA_s name; PA_i rc]) (A := A_FMT_err) (lo := lo) (canary := canary); clear FG;
            [ exact Ha0 | exact Ha1 | apply stderr_wfile0_wfile; exact SF
            | apply fmt_bytes_at; [exact MI | vm_compute; reflexivity | unfold A_FMT_err; lia | vm_compute; discriminate]
            | apply forall_range_b; vm_compute; reflexivity
            | apply pass1_ok_err
            |
            | apply printf_pieces_err; [lia| exact RC]
            | apply fp_calls_err
            | exact ST | exact LO | exact GLO | exact QHI | exact SSP | exact MI | exact FRM
            | unfold A_FMT_err; lia
            | vm_compute; discriminate ].

          cbn [args_ok arg_ok]. split; [| split; [| exact I]].
          -- exists (zb slack). subst a2. rewrite unsigned_lit by lia.
             assert (BY : bytes_at usegs m An (zb (name ++ 0 :: slack))).
             { apply fmt_bytes_at; [exact MI| exact RB| lia|]. unfold zlength in *. rewrite length_app. cbn [Datatypes.length]. lia. }
             unfold zb in BY |- *. rewrite map_app in BY. cbn [map] in BY.
             unfold FPRINTF_DEPTH, GLOBALS_TOP, VF_FRAME in *. unfold zlength in *. rewrite length_map.
             repeat (split; [first [exact BY | exact NRF | lia] |]). lia.
          -- split; [exact RC|]. exact Ha3.
        * intros [|[[] [b s']]] ms' [H1 H2]; cbn in H1, H2 |- *; [exact I|].
          destruct H1 as (x5 & x6 & x7 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & Ft & fc' & m' & E & MU & WM & MI' & FRM' & FOK & ST' & SF' & SSP').
          exists x5, x6, x7, b0, b1, b2, b3, b4, b5, b6, b7, x28, x29, x30, x31, Ft, fc', m'.
          repeat (split; [assumption|]). exact H2.
    - intros [[] s'] ms' H'. exact H'.
  Qed.
End CheckErr.

Definition A_MSG_DEFL_END : Z := 0x1061b.
Definition A_MSG_UNEXPECTED_DICT : Z := 0x104b2.
Definition A_MSG_BAD_INFLATE_DICT : Z := 0x1040f.
Lemma defl_end_bytes : ro_bytes_b usegs A_MSG_DEFL_END (zb MSG_DEFL_END) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma unexp_dict_bytes : ro_bytes_b usegs A_MSG_UNEXPECTED_DICT (zb MSG_UNEXPECTED_DICT) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma bad_dict_bytes : ro_bytes_b usegs A_MSG_BAD_INFLATE_DICT (zb MSG_BAD_INFLATE_DICT) = true.
Proof. vm_compute. reflexivity. Qed.
