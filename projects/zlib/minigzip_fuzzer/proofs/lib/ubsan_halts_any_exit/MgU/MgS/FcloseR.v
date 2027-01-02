(** * MgS.FcloseR —         (minigzip S2, 2026-11-03): musl's fclose (0x27888) on a fopen'd read FILE whose lock
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
    word is -1, against [GzStdioMg.mg_fclose].

    As [MgS.Fclose] for a write FILE, except fflush (0x27b08) has nothing to write (wpos = wbase = 0) and, with
    nothing unread (rpos = rend), no seek; the flags word is 8 (or 24 after EOF), so not F_PERM.  A read FILE
    closed with bytes still buffered is [munr] in the model (the harness never does it). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Bytes ITree Nodes Decode SysStep MonadX Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require GzMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocTree.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RF_free_spec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_stdio_write.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require Import MuslSys.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgS Require Import MKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FileCells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import StdioWriteF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fdopen.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fwrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fclose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import StdioReadF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fread.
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

Local Ltac br_lit :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    first [ if_true | if_false
          | replace c with false
              by (symmetry; rewrite bv_lts_zero_r, unsigned_lit by lia; apply Z.leb_gt; lia); cbv_concl_iota
          | replace c with true
              by (symmetry; rewrite bv_lts_zero_r, unsigned_lit by lia; apply Z.leb_le; lia); cbv_concl_iota
          | replace c with true by (timeout 5 (vm_compute; reflexivity)); cbv_concl_iota (* timeout-ok: bounds one branch of a first/try so that a failing branch stops and the next one runs *)
          | replace c with false by (timeout 5 (vm_compute; reflexivity)); cbv_concl_iota ] (* timeout-ok: bounds one branch of a first/try so that a failing branch stops and the next one runs *)
  | |- evt _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => idtac
  end.

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Section FcloseRProof.
  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
            (m0 : mem) (st : GSt) (f : mfile) (bp : bptr) (Fp fd : Z) (LB : list block) (lo B : Z) (errv : word).
  Notation usp := (bv_unsigned sp).
  Notation POST := (fclose_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB lo B m0 st).

  Hypothesis FPTR : mf_ptr f = (bp, Fp).
  Hypothesis FFD : mf_fd f = fd.
  Hypothesis FWR : mf_wr f = false.
  Hypothesis RF0 : rfile_st m0 Fp fd (-1) (mf_buf f) (mf_eof f).
  Hypothesis FD : 3 <= fd < 2 ^ 31.
  Hypothesis RH : RHEAP (gs_p st) ((bp, Fp, 1264) :: LB) m0.
  Hypothesis RBR : rblock_range Fp 1264.
  Hypothesis OFL0 : ofl_cells m0 Fp.
  Hypothesis AUX : rauxv_ok m0 B.
  Hypothesis SPB : usp <= B.
  Hypothesis ST0 : stk usegs m0 lo usp.
  Hypothesis CEIL : alloc_ceiling <= lo.
  Hypothesis GLO : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
  Hypothesis LO : lo <= usp - FCLOSE_STACK.
  Hypothesis ERR : rw_cells usegs m0 (errno_addr tp) [C4 errv].
  Hypothesis TP : tp = wz RATP.
  Hypothesis MI0 : mem_inv usegs m0.
  Hypothesis SPHI : usp < 2 ^ 64.

  Lemma fcloseR_main : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    implM usegs (mg_fclose f) st POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz Fp) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr Symbols.Ubsan.s_fclose)) fc None m0 (seg_rom usegs)).
  Proof.
    intros until t6.
    pose proof RBR as (RA0 & RA16 & _ & RAC & RAI).
    assert (TPv : bv_unsigned tp = (symaddr (Symbols.Ubsan.s_builtin_tls + 0x24)%Z) + 164) by (rewrite TP; unfold RATP; apply unsigned_lit; lia).
    pose proof LO as LO'; unfold FCLOSE_STACK, RFREE_STACK in LO'.
    pose proof (munch_refl [(lo, usp); (Fp, Fp + 232); (errno_addr tp, errno_addr tp + 4); ((symaddr Symbols.Ubsan.s_ofl_head), 399256)] m0)
      as MU.
    pose proof (wmono_refl usegs m0) as WM.
    pose proof ST0 as ST; pose proof MI0 as MI; pose proof ERR as ERRs; pose proof OFL0 as [OFLL OFLH].
    unfold OFL_LOCK, OFL_HEAD in OFLL, OFLH.
    destruct (RHEAP_globals_mg _ _ _ RH) as (NL & GOT & GUARD);
      unfold MgU.MallocP.RMallocRep.RGOT_SSP, MgU.MallocP.RMallocRep.RSSP_GUARD, MgU.MallocP.RMallocRep.RNEED_LOCKS in GOT, GUARD, NL.
    (* the model: a read FILE flushes nothing; bytes still unread are [munr] *)
    unfold mg_fclose; rewrite FFD, FWR, FPTR; apply implM_bind_cps.
    pose proof RF0 as RF.
    destruct (mf_buf f) as [|x b'] eqn:EB.
    2:{ replace (zlen (x :: b') =? 0) with false by (symmetry; apply Z.eqb_neq; unfold zlen; cbn [length]; lia).
        lazymatch goal with |- implM _ ?c _ _ _ => let c' := eval cbv beta iota in c in change c with c' end.
        apply implM_unr. }
    replace (zlen (@nil Z) =? 0) with true by reflexivity.
    lazymatch goal with |- implM _ ?c _ _ _ => let c' := eval cbv beta iota in c in change c with c' end.
    apply implM_ret.
    (* the FILE: rpos = rend, flags 8 (24 after EOF) *)
    assert (FCg : exists R fl mo, (fl = 8 \/ fl = 24) /\
              rw_cells usegs m0 Fp (ffile_cells Fp (wz fl) R R 0 0 0 fd mo (-1) (-1))).
    { destruct RF as [(_ & _ & FC & _) | RA].
      - exists 0, 8, (wz 0). split; [left; reflexivity | exact FC].
      - destruct (rfile_act_empty _ Fp fd (-1) _ ltac:(lia) ltac:(lia) RA) as (R & ju & jb & FC & _ & _).
        exists R, (if mf_eof f then 24 else 8), (wz (-1)).
        split; [destruct (mf_eof f); [right | left]; reflexivity | exact FC]. }
    destruct FCg as (R & fl & mo & Hfl & FC).
    clear RF.
    unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK in FC.
    destruct Hfl as [-> | ->].
    (* fclose -> fflush(f): lock < 0; wpos = wbase = 0 *)
    all: carve_frame 48%nat ST.
    all: lazymatch goal with H : rw_cells _ _ (usp + -48) _ |- _ => rename H into FRC end.
    all: do 8 zstep8.
    all: carve_frame 32%nat ST.
    all: lazymatch goal with H : rw_cells _ _ (usp + -80) _ |- _ => rename H into FRF end.
    all: do 6 zstep8.
    all: if_cases KF; zify_cond KF;
      [ exfalso; rewrite ?unsigned_lit in KF by lia;
        try (change 18446744073709551615 with (Z.ones 64) in KF; rewrite Z.land_ones, Z.mod_small in KF by lia);
        lia | ].
    all: do 3 zstep8. all: br_lit. all: do 4 zstep8.
    all: first [ br_lit | (if_cases KE; zify_cond KE; rewrite ?unsigned_lit in KE by lia; try (exfalso; lia)) ].
    (* rpos = rend: no seek; the five pointers zeroed; unlocked: return 0 *)
    all: do 3 zstep8.
    all: first [ br_lit
               | (if_cases KR; zify_cond KR;
                  try (change 18446744073709551615 with (Z.ones 64) in KR;
                       rewrite ?Z.land_ones, ?Z.mod_small in KR by lia);
                  rewrite ?unsigned_lit in KR by lia; try (exfalso; lia)) ].
    all: do 7 zstep8. all: br_lit.
    all: do 7 zstep8.
    all: release_frame FRF ST (usp + -48).
    (* fclose: pipe_pid 0; f->close = __stdio_close: the close syscall *)
    all: do 3 zstep8. all: br_lit. all: do 4 zstep8.
    all: carve_frame 16%nat ST.
    all: lazymatch goal with H : rw_cells _ _ (usp + -64) _ |- _ => rename H into FRS end.
    all: do 6 zstep8.
    all: apply evt_done; cbv beta.
    all: apply implM_bind_cps; unfold g_sys_close.
    all: replace (fd =? -1) with false by (symmetry; apply Z.eqb_neq; lia).
    all: replace (fd_rangeb fd) with true
           by (symmetry; unfold fd_rangeb; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    all: lazymatch goal with |- implM _ ?c _ _ _ =>
           let c' := eval cbv beta zeta iota delta [orb] in c in change c with c' end.
    all: apply implM_sysk.
    all: step_ecall; split;
      [ at_node_red; split_spine; try reflexivity; try lia; rewrite (sx32_small fd) by lia; reflexivity
      | intros rsp r Hd; apply dec_rz_Some in Hd as [(e2 & -> & -> & He2) | (-> & Hz & _)];
        [ replace (- e2 =? 0) with false by (symmetry; apply Z.eqb_neq; lia); apply implM_ret;
          unfold efferr, eff0; sys_nret
        | unfold zero_ok in Hz; apply Z.eqb_eq in Hz; subst r; cbv beta iota;
          replace (0 =? 0) with true by reflexivity;
          apply implM_bind_cps; apply implM_upd; unfold eff0; sys_nret ] ].
    all: zstep8.
    all: call_sp sysret_spec; [ exact ST | eassumption | assumption | lia | left; lia | lia | ].
    all: try clear ST; rename PC into ST; rename POST into ERR2.
    all: unfold sysret_val, sysret_errno in *.
    all: lazymatch goal with
         | He2 : 1 <= ?e <= 4095 |- _ => rewrite (errno_of_errno_ret e) in * by lia
         | |- _ => rewrite (errno_of_lit 0) in * by lia
         end.
    all: do 4 zstep8.
    all: release_frame FRS ST (usp + -48).
    (* not F_PERM (the flags byte read by hand); __unlist_locked_file (empty); __ofl_lock *)
    all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
           lazymatch goal with FCx : rw_cells usegs mm Fp (C4 (wz ?fl) :: ?cs') |- _ =>
             pose proof (u8ro_read usegs mm Fp (cells_bytes (C4 (wz fl) :: cs')) 0 (b8 fl) (wz Fp)
                           (proj2 (proj1 FCx)) eq_refl
                           ltac:(lia) ltac:(unfold wa; rewrite Z.add_0_r; reflexivity)) as RDF end end.
    all: do 4 zstep8. all: br_lit. all: do 4 zstep8. all: br_lit. all: zstep8.
    all: carve_frame 16%nat ST.
    all: lazymatch goal with H : rw_cells _ _ (usp + -64) _ |- _ => rename H into FRO end.
    all: do 7 zstep8. all: do 3 zstep8. all: br_lit. all: zstep8. all: do 5 zstep8.
    all: release_frame FRO ST (usp + -48).
    (* the FILE is the list's only entry: head = f->next = 0 *)
    all: do 4 zstep8. all: br_lit. all: zstep8. all: br_lit.
    all: do 2 zstep8. all: first [if_refl | br_lit].
    all: do 3 zstep8.
    (* __ofl_unlock *)
    all: do 5 zstep8. all: br_lit. all: zstep8.
    (* free(f->getln_buf = NULL): the 8 bytes at f + 168 read by hand (inside the zero tail) *)
    all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
           lazymatch goal with FCx : rw_cells usegs mm Fp ?cs |- _ =>
             pose proof (bytes_at_read usegs mm Fp (cells_bytes cs) 168 8 (proj2 (proj1 FCx)) ltac:(lia)
                           ltac:(rewrite (cells_bytes_length cs (proj1 (proj1 FCx))); cbn; lia)) as RDG end end.
    all: replace (firstn 8 (skipn (Z.to_nat 168) (cells_bytes _))) with (repeat (b8 0) 8) in RDG by reflexivity.
    all: unfold wa in RDG.
    all: zstep8. all: zstep8.
    all: zstep8. all: zstep8. all: br_lit. all: zstep8.
    all: do 2 zstep8.
    (* free(f) *)
    all: apply evt_done; cbv beta.
    all: try (apply implM_ret; apply evt_done; cbv beta).
    all: apply implM_bind_cps; unfold g_free; apply implM_lift.
    all: lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (RHm : RHEAP (gs_p st) ((bp, Fp, 1264) :: LB) mm)
        by (eapply RHEAP_frame_proof; [exact RH | exact MU | exact WM |];
            apply Forall_cons; [left; cbn [fst snd]; lia |];
            apply Forall_cons; [right; right; exists (bp, Fp, 1264); split; [left; reflexivity | cbn; lia] |];
            apply Forall_cons;
              [ right; left; unfold MgU.MallocP.RMallocRep.RLIBC, MgU.MallocP.RMallocRep.RCTX, MgU.MallocP.RMallocRep.RSSP_GUARD, MgU.MallocP.RMallocRep.RGOT_SSP;
                cbn [fst snd]; lia |];
            apply Forall_cons;
              [ right; left; unfold MgU.MallocP.RMallocRep.RLIBC, MgU.MallocP.RMallocRep.RCTX, MgU.MallocP.RMallocRep.RSSP_GUARD, MgU.MallocP.RMallocRep.RGOT_SSP;
                cbn [fst snd]; lia |];
            apply Forall_nil);
      assert (AUXm : rauxv_ok mm B)
        by (eapply rauxv_ok_frame; [exact AUX | exact MU | exact WM |];
            repeat (apply Forall_cons; [cbn [fst snd]; unfold RAUXV_CELL; split; lia |]); apply Forall_nil)
    end.
    all: assert (Hsp48 : bv_unsigned (wz (usp + -48)) = usp + -48) by (apply unsigned_lit; lia).
    all: eapply implM_mono;
      [ eapply rfree_spec_proof with (LB := (bp, Fp, 1264) :: LB) (A := Fp) (n := 1264) (lo := lo) (B := B);
        [ lazymatch goal with |- RHEAP (gs_p ?s0) _ _ => replace (gs_p s0) with (gs_p st) by (cbn; reflexivity) end;
          exact RHm
        | left; reflexivity | exact AUXm | rewrite Hsp48; lia | rewrite Hsp48; exact ST | exact CEIL
        | rewrite Hsp48; unfold RFREE_STACK; lia | exact ERR2 | assumption | exact TP | reflexivity ]
      | ].
    all: intros uf p2 ms2 PF.
    all: destruct PF as (y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & y14 & m3 & ->
                         & MI3 & ST3 & ERR3 & AUX3 & PRES3 & EFA & ESO & RH3).
    all: rewrite Hsp48 in ST3, PRES3.
    all: rewrite fc_lb_remove_head in PRES3, RH3 by exact (RHEAP_blocks_nodup_proof _ _ _ RH).
    all: pose proof (rheap_pres_rw_cells _ _ _ _ _ _ PRES3 FRC ltac:(left; lia)) as FRC3.
    all: pose proof (rheap_pres_rw_cells _ _ _ _ _ _ PRES3 OFLL
                       ltac:(right; left; unfold MgU.MallocP.RMallocRep.RLIBC, MgU.MallocP.RMallocRep.RCTX, MgU.MallocP.RMallocRep.RERRNO,
                                 MgU.MallocP.RMallocRep.RSSP_GUARD, MgU.MallocP.RMallocRep.RGOT_SSP; cbn; lia)) as OFLL3.
    all: pose proof (rheap_pres_rw_cells _ _ _ _ _ _ PRES3 OFLH
                       ltac:(right; left; unfold MgU.MallocP.RMallocRep.RLIBC, MgU.MallocP.RMallocRep.RCTX, MgU.MallocP.RMallocRep.RERRNO,
                                 MgU.MallocP.RMallocRep.RSSP_GUARD, MgU.MallocP.RMallocRep.RGOT_SSP; cbn; lia)) as OFLH3.
    all: replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_fclose + 0xac)%Z))) with (wz (symaddr (Symbols.Ubsan.s_fclose + 0xac)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    all: apply implM_ret.
    all: do 8 zstep8.
    all: release_frame FRC3 ST3 (bv_unsigned sp).
    all: lazymatch goal with
         | He2 : 1 <= ?e <= 4095 |- _ =>
             replace (- e =? 0) with false by (symmetry; apply Z.eqb_neq; lia);
             change (if false then 0 else -1) with (-1)
         | |- _ => change (if 0 =? 0 then 0 else -1) with 0
         end.
    all: unfold fclose_post; sys_finish.
    all: try exact ERR3. all: try exact AUX3. all: try exact RH3.
    all: try (split; [exact OFLL3 | exact OFLH3]).
    all: try (eapply rpres_but_munch_pres; [exact MU | exact WM | exact PRES3 | lia |];
              intros a Hc Ho; eapply fc_outside; [exact RH | exact CEIL | exact GLO | lia | lia | lia | exact Hc | exact Ho]).
    all: try (etransitivity; [exact EFA |]; cbn; reflexivity).
    all: try (etransitivity; [exact ESO |]; cbn; reflexivity).
    all: try (first [left; reflexivity | right; reflexivity]).
  Qed.

End FcloseRProof.

(** fclose(f) on a read FILE whose lock word is -1. *)
Definition fcloseR_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : GSt) (f : mfile) (bp : bptr) (Fp fd : Z)
         (LB : list block) (lo B : Z) (errv : word),
    mf_ptr f = (bp, Fp) -> mf_fd f = fd -> mf_wr f = false -> rfile_st m Fp fd (-1) (mf_buf f) (mf_eof f) ->
    3 <= fd < 2 ^ 31 ->
    RHEAP (gs_p st) ((bp, Fp, 1264) :: LB) m -> rblock_range Fp 1264 -> ofl_cells m Fp ->
    rauxv_ok m B -> bv_unsigned sp <= B -> stk usegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo ->
    lo <= bv_unsigned sp - FCLOSE_STACK -> rw_cells usegs m (errno_addr tp) [C4 errv] -> tp = wz RATP ->
    mem_inv usegs m -> a0 = wz Fp ->
    implM usegs (mg_fclose f) st (fclose_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB lo B m st)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr Symbols.Ubsan.s_fclose)) fc None m (seg_rom usegs)).

Theorem fcloseR_proof : fcloseR_stmt.
Proof.
  unfold fcloseR_stmt. intros until errv.
  intros FPTR FFD FWR RF FD RH RBR OFL AUX SPB ST CEIL GLO LO ERR TP MI ->.
  pose proof (bv_unsigned_in_range 64 sp) as SPHI. unfold bv_modulus in SPHI. cbn in SPHI.
  eapply fcloseR_main; try eassumption; lia.
Qed.

End WithCeiling.
