(** * MgS.FwriteL —         (minigzip S2, 2026-11-03): musl's fwrite (0x287d0) on a fopen'd write FILE whose lock
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
    word is -1 or 0 ([MgU.MgS.Lock.lock_ok]), against [GzStdioMg.mg_fwrite].

    Lock -1 is [MgS.Fwrite].  Lock 0: __lockfile ([MgU.MgS.Lock.lockfile0_spec]: the word becomes tid, s5 = 1), the same
    __fwritex (0x28698) as [MgS.Fwrite] walks, with the lock word tid, then __unlockfile ([MgU.MgS.Lock.unlockfile_spec])
    before the count test, so the FILE leaves with lock 0. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Bytes ITree Nodes Decode SysStep MonadX Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_memcpy.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_stdio_write.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require F_sn_write.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require F_fwritex_gen.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgS Require Import MKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FileCells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import StdioWriteF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fwrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Lock.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation usegs := ImageU.usegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation b8 := (Z_to_bv 8).

Local Ltac lit8_fix :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m ?a (Z_to_le_bytes 8 ?z)) _) =>
      is_Zlit z;
      change (write_to_mem m a (Z_to_le_bytes 8 z)) with (write_to_mem m a (le8 (wz z))); mem_after_store
  | _ => idtac
  end.
Local Ltac zstep8 := zstep; lit8_fix.

Local Definition fwh (P : Prop) : Prop := P.
Local Ltac fwh_hide H := let T := type of H in change (fwh T) in H.

Local Ltac br_lit :=
  lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    first [ if_true | if_false | replace c with false
              by (symmetry; rewrite bv_lts_zero_r, unsigned_lit by lia; apply Z.leb_gt; lia)
          | replace c with true
              by (symmetry; rewrite bv_lts_zero_r, unsigned_lit by lia; apply Z.leb_le; lia)
          | replace c with true by (timeout 5 (vm_compute; reflexivity)) (* timeout-ok: bounds one branch of a first/try so that a failing branch stops and the next one runs *)
          | replace c with false by (timeout 5 (vm_compute; reflexivity)) ]; (* timeout-ok: bounds one branch of a first/try so that a failing branch stops and the next one runs *)
    cbv_concl_iota
  | |- evt _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => idtac
  end.

(** __lockfile at the call: [cs] the FILE head with lock 0 as [FC] (unfolded) shows it; FC is the new head. *)
Local Ltac fw_lock FC Fp cs :=
  let FCf := fresh "FCf" in
  (lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
     assert (FCf : rw_cells usegs mm Fp cs)
       by (unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK; exact FC) end);
  eapply evt_cut;
  [ eapply lockfile0_spec; first [ exact FCf | eassumption | lia ]
  | ];
  let msl := fresh "msl" in let A0l := fresh "A0l" in let MUl := fresh "MUl" in let WMl := fresh "WMl" in
  let MIl := fresh "MIl" in let FCl := fresh "FCl" in
  intros msl (?&?&?&?&?&?&?&?&?&?&?&?&?&?&?&?ml & -> & A0l & MUl & WMl & MIl & FCl);
  cbv beta iota in A0l; (lazymatch type of A0l with ?x = _ => subst x end);
  lazymatch type of MUl with munch _ ?mm ?mm' => transport_after_call usegs mm mm' MUl WMl end;
  try clear MUl WMl; try clear FCf; try clear FC;
  lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (wz ?r)) _ _ _ _) =>
    replace (ret_pc (wz r)) with (wz r) by (apply bv_eq; vm_compute; reflexivity) end;
  pose proof FCl as FC; unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK in FC.

(** __unlockfile at the call: [FCx] the FILE head with lock tid (folded); [FCu] names the head with lock 0. *)
Local Ltac unlock_call FCx FCu :=
  eapply evt_cut;
  [ eapply unlockfile_spec; first [ exact FCx | eassumption | lia ]
  | ];
  let msu := fresh "msu" in let MUu := fresh "MUu" in let WMu := fresh "WMu" in let MIu := fresh "MIu" in
  intros msu (?&?&?&?&?&?&?&?&?&?&?&?&?&?&?&?mu & -> & _ & MUu & WMu & MIu & FCu);
  lazymatch type of MUu with munch _ ?mm ?mm' => transport_after_call usegs mm mm' MUu WMu end;
  try clear MUu WMu;
  lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (wz ?r)) _ _ _ _) =>
    replace (ret_pc (wz r)) with (wz r) by (apply bv_eq; vm_compute; reflexivity) end.

Section WithCeiling.
Context {CE__ : Ceiling}.

Definition fwriteL_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (Fp fd lk : Z) (f : mfile) (lo : Z) (canary : word) (m : mem) (st : GSt)
    : (Z * mfile) -> GSt -> machine_state -> Prop :=
  fun r st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (fst r)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(bv_unsigned sp - FWRITE_STACK, bv_unsigned sp); (Fp, Fp + 1264)] m m' /\ wmono usegs m m'
    /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp) /\ ssp_cells m' canary /\ gs_p st' = gs_p st
    /\ snd r = mf_with_buf (mf_buf (snd r)) f /\ wfile_st m' Fp fd lk (mf_buf (snd r))
    /\ lock_ok m' tp Fp lk.

Section FwriteProof0.
  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
            (m0 : mem) (st : GSt) (f : mfile) (Fp fd : Z) (s : list Z) (S lo tid : Z) (canary : word).
  Notation usp := (bv_unsigned sp).
  Notation b := (mf_buf f).
  Notation POST := (fwriteL_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp fd 0 f lo canary m0 st).

  Hypothesis FFD : mf_fd f = fd.
  Hypothesis WF0 : wfile_st m0 Fp fd 0 b.
  Hypothesis FD : 3 <= fd < 2 ^ 31.
  Hypothesis ST0 : stk usegs m0 lo usp.
  Hypothesis LO : lo <= usp - FWRITE_STACK.
  Hypothesis GLO : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
  Hypothesis Fp0 : 0 < Fp.
  Hypothesis FPLO : Fp + 1264 <= lo.
  Hypothesis FPR : Fp + 1264 <= 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= Fp.
  Hypothesis SSP0 : ssp_cells m0 canary.
  Hypothesis MI0 : mem_inv usegs m0.
  Hypothesis SRC0 : bytes_at usegs m0 S (to_bytes s).
  Hypothesis S0 : 0 <= S < 2 ^ 64.
  Hypothesis Shi : S + zlen s <= 2 ^ 64.
  Hypothesis SEPS : s = [] \/ ((S + zlen s <= lo \/ usp <= S) /\ (S + zlen s <= Fp \/ Fp + 1264 <= S)).
  Hypothesis LENS : zlen b + zlen s <= 2 ^ 26.
  Hypothesis SPHI : usp < 2 ^ 64.
  Hypothesis TP : tp = wz MgU.MallocP.RMallocRep.RATP.
  Hypothesis FPA : Fp mod 8 = 0.
  Hypothesis TID0 : rw_cells usegs m0 (bv_unsigned tp + -168) [C4 (wz tid)].
  Hypothesis TIDR : 0 < tid < 2 ^ 30.

  Lemma fwrite_main0 : forall (t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    implM usegs (mg_fwrite f s) st POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz 1) (wz (zlen s)) (wz Fp) a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr Symbols.Ubsan.s_fwrite)) fc None m0 (seg_rom usegs)).
  Proof.
    intros until t6.
    pose proof SSP0 as [GOT GUARD]. unfold got_ssp, ssp_guard in GOT, GUARD.
    assert (TPv : bv_unsigned tp = (symaddr (Symbols.Ubsan.s_builtin_tls + 0x24)%Z) + 164) by (rewrite TP; unfold MgU.MallocP.RMallocRep.RATP; apply unsigned_lit; lia).
    pose proof (munch_refl [(usp - 176, usp); (Fp, Fp + 232)] m0) as MU.
    pose proof (wmono_refl usegs m0) as WM.
    pose proof LO as LO'; unfold FWRITE_STACK, WVF_DEPTH in LO'.
    pose proof ST0 as ST; pose proof MI0 as MI; pose proof TID0 as TID.
    unfold zlen in *.
    pose proof (length_to_bytes s) as LTB.
    assert (WB : (length b <= 1024)%nat /\ wbuf_cells m0 Fp b /\
                 ((rw_cells usegs m0 Fp (ffile_cells Fp (wz 4) 0 0 0 0 0 fd (wz 0) 0 (-1)) /\ b = [])
                  \/ rw_cells usegs m0 Fp (ffile_cells Fp (wz 4) 0 0 (Fp + 1264) (Fp + 240 + Z.of_nat (length b))
                                             (Fp + 240) fd (wz (-1)) 0 (-1)))).
    { destruct WF0 as [(Eb & FC & junk & BUF) | (BL & FC & WBc)].
      - rewrite Eb. split; [cbn; lia|]. split; [eapply wbuf_fresh; [lia | lia | exact BUF] |].
        left; split; [exact FC | reflexivity].
      - unfold zlen in BL, FC. split; [lia|]. split; [exact WBc|]. right; exact FC. }
    destruct WB as (BL & WB & [(FC & Eb) | FC]).
    all: try (assert (LB0 : length b = 0%nat) by (rewrite Eb; reflexivity)).
    all: destruct (wbuf_parts _ _ _ WB) as (u & j & BU & BB & BR); clear WB.
    all: unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK in FC.
    all: pose proof SRC0 as SRC.
    all: fwh_hide BU; fwh_hide BB; fwh_hide BR; fwh_hide SRC.
    all: unfold mg_fwrite; rewrite FFD.
    all: destruct SEPS as [Es | (SEP1 & SEP2)];
      [assert (LS0 : length s = 0%nat) by (rewrite Es; reflexivity) |].
    all: lazymatch goal with |- implM _ (if ?c then _ else _) _ _ _ => destruct c eqn:CMP end; unfold FBUFSIZ in CMP;
      [apply Z.ltb_lt in CMP | apply Z.ltb_ge in CMP]; unfold zlen in CMP.
    all: try (exfalso; lia).
    all: lazymatch goal with
         | |- implM _ (mbind _ _) _ _ _ => apply implM_bind_cps; apply implM_steps
         | |- implM _ (mret _) _ _ _ => apply implM_ret
         end.
    (* fwrite: FLOCK (lock 0): __lockfile, then __fwritex(src, n, f) *)
    all: carve_frame 64%nat ST.
    all: lazymatch goal with H : rw_cells _ _ (usp + -64) _ |- _ => rename H into FRW end.
    all: do 13 zstep8.
    all: zstep8. all: br_lit. all: do 3 zstep8.
    all: first [ fw_lock FC Fp (ffile_cells Fp (wz 4) 0 0 0 0 0 fd (wz 0) 0 (-1))
               | fw_lock FC Fp (ffile_cells Fp (wz 4) 0 0 (Fp + 1264) (Fp + 240 + Z.of_nat (length b))
                                  (Fp + 240) fd (wz (-1)) 0 (-1)) ].
    all: do 5 zstep8.
    all: rewrite ?Z.mul_1_r.
    (* __fwritex: a fresh FILE goes through __towrite *)
    all: carve_frame 64%nat ST.
    all: lazymatch goal with H : rw_cells _ _ (usp + -128) _ |- _ => rename H into FRX end.
    all: do 12 zstep8.
    all: zstep8.
    all: lazymatch goal with
         | Eb : mf_buf _ = [] |- _ => br_lit
         | _ => idtac
         end.
    all: lazymatch goal with
         | Eb : mf_buf _ = [] |- _ => idtac
         | _ => if_cases KW; zify_cond KW;
                [ exfalso; rewrite ?unsigned_lit in KW by lia;
                  try (change 18446744073709551615 with (Z.ones 64) in KW; rewrite Z.land_ones, Z.mod_small in KW by lia);
                  lia | ]
         end.
    all: lazymatch goal with
         | Eb : mf_buf _ = [] |- _ =>
             do 2 zstep8; do 7 zstep8; br_lit; do 10 zstep8; zstep8; br_lit; do 2 zstep8
         | _ => idtac
         end.
    all: do 3 zstep8.
    all: if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia; try (exfalso; lia).
    (* ---- n does not fit: tail call f->write = __stdio_write(f, src, n) ---- *)
    all: lazymatch goal with
         | CMP : 1024 - _ < _ |- _ =>
             do 13 zstep8; release_frame FRX ST (usp + -64);
             apply evt_done; cbv beta;
             unfold fwh in BU, BB, BR, SRC;
             eapply implM_mono;
               [ eapply stdio_writeF_proof;
                 [ unfold zlength; rewrite ?LB0; cbn [Z.of_nat]; rewrite ?Z.add_0_r;
                   unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK; exact FC
                 | eapply cb_bytes; eapply (rw_cells_transport usegs); [exact BB | exact MU | exact WM |];
                   cbn [disjoint_from cells_size csize]; lia
                 | eapply bytes_at_transport; [exact SRC | exact MU |]; cbn [disjoint_from]; rewrite LTB; lia
                 | reflexivity | reflexivity | reflexivity | exact FD
                 | rewrite unsigned_lit by lia; exact ST | rewrite unsigned_lit by lia; unfold WVF_DEPTH; lia
                 | unfold GLOBALS_TOP; lia | split; [exact GOT | exact GUARD] | assumption | lia | lia
                 | unfold got_ssp; lia | unfold ssp_guard; lia
                 | unfold zlength; lia | unfold zlength; lia | unfold zlength; lia | lia
                 | unfold zlength; lia | right; unfold zlength; lia
                 | right; rewrite unsigned_lit by lia; unfold zlength; lia ]
               | ]
         | _ => idtac
         end.
    all: lazymatch goal with
         | |- forall (_ : unit) (_ : GSt) (_ : machine_state), _ -> _ =>
             intros u0 st2 ms2 PW;
             destruct PW as (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & m2 & ->
                             & MUw & WMw & MIw & STw & FCw & SSPw & EPw);
             rewrite unsigned_lit in MUw, STw by lia; unfold WVF_DEPTH in MUw;
             lazymatch type of MUw with munch _ ?mm ?mm' => transport_after_call usegs mm mm' MUw WMw end;
             try clear ST; rename STw into ST;
             replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_fwrite_unlocked + 0x58)%Z))) with (wz (symaddr (Symbols.Ubsan.s_fwrite_unlocked + 0x58)%Z)) by (apply bv_eq; vm_compute; reflexivity);
             apply implM_ret
         | _ => idtac
         end.
    (* ---- n fits: memcpy to wpos, wpos += n ---- *)
    all: lazymatch goal with
         | CMP : _ <= 1024 - _ |- _ =>
             do 3 zstep8; br_lit; do 3 zstep8;
             unfold fwh in BR; pose proof (cb_len _ _ _ _ BR) as LBR;
             replace (1024 - length b)%nat with (length s + (1024 - length b - length s))%nat in BR, LBR by lia;
             destruct (cb_split2 _ _ _ _ _ BR LBR) as [DST0 REST]; clear BR LBR;
             fwh_hide REST;
             pose proof (rw_cells_transport usegs _ _ _ _ _ DST0 MU WM
                           ltac:(cbn [disjoint_from cells_size csize]; lia)) as DST;
             clear DST0;
             apply (munch_weaken _ [(usp - 176, usp); (Fp, Fp + 232);
                       (Fp + 240 + Z.of_nat (length b), Fp + 240 + Z.of_nat (length b) + Z.of_nat (length s))]) in MU;
               [| intros xq Hxq; cbn [outside] in *; tauto];
             try (rewrite LB0 in DST, MU; cbn [Z.of_nat] in DST, MU; rewrite ?Z.add_0_r in DST, MU)
         | _ => idtac
         end.
    all: lazymatch goal with
         | CMP : _ <= 1024 - _ |- _ =>
             unfold fwh in SRC;
             eapply evt_cut;
               [ eapply MgU.P.F_fwritex_gen.memcpy_callw with (src := to_bytes s) (junk := firstn (length s) j);
                 [ first [ (eapply bytes_at_transport; [exact SRC | exact MU |]; cbn [disjoint_from]; rewrite LTB; lia)
                         | (rewrite Es; apply bytes_at_nil; lia) ]
                 | rewrite Nat2Z.id; exact LTB | rewrite Nat2Z.id; exact DST | lia | lia | lia | lia | assumption ]
               | ];
             intros msc (c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & c8 & c9 & c10 & c11 & c12 & c13 & mc & ->
                         & MUc & WMc & MIc & DSTc & SRCc);
             lazymatch type of MUc with munch _ ?mm ?mm' => transport_after_call usegs mm mm' MUc WMc end;
             try clear MUc WMc;
             replace (ret_pc (wz (symaddr (Symbols.Ubsan.s___fwritex + 0x104)%Z))) with (wz (symaddr (Symbols.Ubsan.s___fwritex + 0x104)%Z)) by (apply bv_eq; vm_compute; reflexivity);
             do 13 zstep8; release_frame FRX ST (usp + -64)
         | _ => idtac
         end.
    (* fwrite: FUNLOCK, then k == n, so nmemb *)
    all: rewrite ?Z.add_0_l. all: try unfold zlength.
    all: zstep8. all: zstep8. all: br_lit. all: do 2 zstep8.
    all: lazymatch goal with
         | CMP : 1024 - _ < _ |- _ =>
             pose proof SSPw as [GOTw GUARDw]; unfold got_ssp, ssp_guard in GOTw, GUARDw;
             try clear MUw WMw;
             unlock_call FCw FCu
         | CMP : _ <= 1024 - _ |- _ =>
             lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
               assert (FCf : rw_cells usegs mm Fp (ffile_cells Fp (wz 4) 0 0 (Fp + 1264)
                                (Fp + 240 + Z.of_nat (length (b ++ s))) (Fp + 240) fd (wz (-1)) tid (-1)))
                 by (rewrite length_app, Nat2Z.inj_add; rewrite ?LB0; cbn [Z.of_nat]; rewrite ?Z.add_0_l, ?Z.add_assoc;
                     unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK; exact FC) end;
             unlock_call FCf FCu
         end.
    all: zstep8. all: first [if_refl | br_lit].
    all: do 13 zstep8.
    all: release_frame FRW ST (bv_unsigned sp).
    all: lazymatch goal with |- context [Z.land (Z.land ?x 18446744073709551615) ?n] =>
           replace (Z.land (Z.land x 18446744073709551615) n) with n
             by (change (Z.land x 18446744073709551615) with (Z.ones 64);
                 rewrite Z.land_comm, Z.land_ones by lia; symmetry; apply Z.mod_small; lia) end.
    all: unfold fwh in *.
    all: unfold fwriteL_post; sys_finish.
    all: try (eapply munch_weaken; [| exact MU]; intros xq Hxq; unfold FWRITE_STACK, WVF_DEPTH in Hxq;
              cbn [outside] in *; repeat split; lia).
    all: try (split; [exact GOT | exact GUARD]). all: try (split; [exact GOTw | exact GUARDw]).
    all: try exact EPw. all: try reflexivity.
    all: try (right; split; [reflexivity | split; [exact FPA | exists tid; split; [eassumption | exact TIDR]]]).
    (* the FILE: active, with [] (after the writev) or [b ++ s] (after the memcpy) buffered, lock 0 *)
    all: right; cbn [mf_buf mf_with_buf snd].
    all: split; [unfold zlen; rewrite ?length_app; cbn [length]; lia |].
    all: split.
    all: try (unfold zlen; cbn [length Z.of_nat]; rewrite Z.add_0_r; exact FCu).
    all: try (unfold zlen; exact FCu).
    all: lazymatch goal with
         | |- wbuf_cells _ _ [] =>
             eapply wbuf_flush;
               [ eapply (rw_cells_transport usegs); [exact BU | exact MU | exact WM | cbn [disjoint_from cells_size csize]; lia]
               | eapply (rw_cells_transport usegs); [exact BB | exact MU | exact WM | cbn [disjoint_from cells_size csize]; lia]
               | eapply (rw_cells_transport usegs); [exact BR | exact MU | exact WM | cbn [disjoint_from cells_size csize]; lia]
               | lia ]
         | |- wbuf_cells _ _ (_ ++ _) =>
             rewrite Nat2Z.id in DSTc;
             eapply wbuf_append;
               [ eapply (rw_cells_transport usegs); [exact BU | exact MU | exact WM | cbn [disjoint_from cells_size csize]; lia]
               | eapply (rw_cells_transport usegs); [exact BB | exact MU | exact WM | cbn [disjoint_from cells_size csize]; lia]
               | first [exact DSTc | (rewrite LB0; cbn [Z.of_nat]; rewrite Z.add_0_r; exact DSTc)]
               | eapply (rw_cells_transport usegs); [exact REST | exact MU | exact WM | cbn [disjoint_from cells_size csize]; lia] ]
         end.
  Qed.

End FwriteProof0.

(** fwrite(src, 1, |s|, f) on a write FILE whose lock word is -1 or 0 ([lock_ok]). *)
Definition fwriteL_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : GSt) (f : mfile) (Fp fd lk : Z) (s : list Z) (S lo : Z)
         (canary : word),
    mf_fd f = fd -> wfile_st m Fp fd lk (mf_buf f) -> lock_ok m tp Fp lk -> 3 <= fd < 2 ^ 31 ->
    stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - FWRITE_STACK -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo ->
    0 < Fp -> Fp + 1264 <= lo -> (Fp + 1264 <= 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= Fp) -> tp = wz MgU.MallocP.RMallocRep.RATP ->
    ssp_cells m canary -> mem_inv usegs m ->
    bytes_at usegs m S (to_bytes s) -> 0 <= S < 2 ^ 64 -> S + zlen s <= 2 ^ 64 ->
    (s = [] \/ ((S + zlen s <= lo \/ bv_unsigned sp <= S) /\ (S + zlen s <= Fp \/ Fp + 1264 <= S))) ->
    zlen (mf_buf f) + zlen s <= 2 ^ 26 ->
    a0 = wz S -> a1 = wz 1 -> a2 = wz (zlen s) -> a3 = wz Fp ->
    implM usegs (mg_fwrite f s) st
      (fwriteL_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp fd lk f lo canary m st)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr Symbols.Ubsan.s_fwrite)) fc None m (seg_rom usegs)).

Theorem fwriteL_proof : fwriteL_stmt.
Proof.
  unfold fwriteL_stmt. intros until canary.
  intros FFD WF LK FD ST LO GLO Fp0 FPLO FPR TP SSP MI SRC S0 Shi SEPS LENS -> -> -> ->.
  pose proof (bv_unsigned_in_range 64 sp) as SPHI. unfold bv_modulus in SPHI. cbn in SPHI.
  destruct LK as [-> | (-> & FPA & tid & TID & TIDR)].
  - eapply implM_mono; [eapply fwrite_proof; eassumption || reflexivity |].
    intros r s' ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU'
                     & WM' & MI' & ST' & SSP' & GP' & E' & WF').
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
    repeat (split; [eassumption || reflexivity |]). left; reflexivity.
  - eapply fwrite_main0; try eassumption; lia.
Qed.

End WithCeiling.
