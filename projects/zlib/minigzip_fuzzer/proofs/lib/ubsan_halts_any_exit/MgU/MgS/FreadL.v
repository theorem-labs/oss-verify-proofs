(** * MgS.FreadL —         (minigzip S2, 2026-11-03): musl's fread (0x28324) on a fopen'd read FILE whose lock word
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
    is -1 or 0 ([MgU.MgS.Lock.lock_ok]), size 1, against [GzStdioMg.mg_fread].

    Lock -1 is [MgS.Fread].  Lock 0: __lockfile at entry ([MgU.MgS.Lock.lockfile0_spec]: the word becomes tid, s5 = 0), the
    same body with the lock word tid, and __unlockfile ([MgU.MgS.Lock.unlockfile_spec]) at each of the loop's exits, so the
    FILE leaves with lock 0.  [fread_loop0] is [MgU.MgS.Fread.fread_loop] with s5 = 0 and the three exits unlocking. *)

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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require Import MuslSys.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgS Require Import MKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FileCells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fwrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import StdioReadF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fread.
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

Local Ltac br_lit :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    first [ if_true | if_false
          | replace c with true by (timeout 5 (vm_compute; reflexivity)); cbv_concl_iota (* timeout-ok: bounds one branch of a first/try so that a failing branch stops and the next one runs *)
          | replace c with false by (timeout 5 (vm_compute; reflexivity)); cbv_concl_iota ] (* timeout-ok: bounds one branch of a first/try so that a failing branch stops and the next one runs *)
  | |- evt _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => idtac
  end.

Local Ltac kfix K :=
  try (change 18446744073709551615 with (Z.ones 64) in K);
  rewrite ?Z.land_ones in K by lia;
  rewrite ?Z.mod_small in K by (unfold zlen in *; lia);
  rewrite ?unsigned_lit in K by (unfold zlen in *; lia).

(** __unlockfile(f) at the call: [FCx] the FILE head with lock tid (folded); [FCu] names the head with lock 0. *)
Local Ltac unlock_call FCx FCu :=
  eapply evt_cut;
  [ eapply unlockfile_spec; first [ exact FCx | eassumption | lia ]
  | ];
  let msu := fresh "msu" in let MUu := fresh "MUu" in let WMu := fresh "WMu" in let MIu := fresh "MIu" in
  intros msu (?&?&?&?&?&?&?&?&?&?&?&?&?&?&?&?mu & -> & _ & MUu & WMu & MIu & FCu);
  pose proof MUu as MUk; pose proof WMu as WMk;
  lazymatch type of MUu with munch _ ?mm ?mm' => transport_after_call usegs mm mm' MUu WMu end;
  try clear MUu WMu;
  lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (wz ?r)) _ _ _ _) =>
    replace (ret_pc (wz r)) with (wz r) by (apply bv_eq; vm_compute; reflexivity) end.

(** A fact the stepper should not see. *)
Local Definition frh (P : Prop) : Prop := P.

Section WithCeiling.
Context {CE__ : Ceiling}.

Section FreadLoop0.
  Variables (sp gp tp s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (Fp fd D n lo tid : Z) (canary : word).
  Notation usp := (bv_unsigned sp).

  Hypothesis FD : 3 <= fd < 2 ^ 31.
  Hypothesis NR : 1 <= n <= 2 ^ 26.
  Hypothesis DSEP : usp <= D.
  Hypothesis DFP : D + n <= Fp \/ Fp + 1264 <= D.
  Hypothesis DTOP : D + n <= 0x800000000000.
  Hypothesis Fp0 : 0 < Fp.
  Hypothesis FPLO : Fp + 1264 <= lo.
  Hypothesis FPR : Fp + 1264 <= 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= Fp.
  Hypothesis LO : lo <= usp - SRF_STACK.
  Hypothesis GLO : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
  Hypothesis TP : tp = wz MgU.MallocP.RMallocRep.RATP.
  Hypothesis FPA : Fp mod 8 = 0.
  Hypothesis TIDR : 0 < tid < 2 ^ 30.

  (** The loop's exit at 0x2842c, the FILE unlocked (lock 0), the tid cell kept. *)
  Definition fr_loop_post0 (dcur l : Z) (f : mfile) (m : mem) (st : GSt)
      : (list Z * mfile) -> GSt -> machine_state -> Prop :=
    fun r st' ms' => exists (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 q0 q1 q2 q3 q4 q5 q6 : word)
                            (m' : mem) (ev : word) (jd : list byte),
      ms' = MS (mkR ra' sp gp tp t0 t1 t2 q0 q1 a0 a1 a2 a3 a4 a5 a6 a7 q2 q3 q4 q5 q6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz (symaddr (Symbols.Ubsan.s_fread_unlocked + 0x108)%Z)) fc None m' (seg_rom usegs)
      /\ q0 = wz Fp /\ q2 = wz n /\ q3 = wz (dcur + zlen (fst r)) /\ q4 = wz (l - zlen (fst r))
      /\ q5 = wz 0 /\ q6 = wz n /\ a0 = wz (n - (l - zlen (fst r)))
      /\ munch [(usp - SRF_STACK, usp); (dcur, dcur + l); (Fp, Fp + 1264); (errno_addr tp, errno_addr tp + 4)] m m'
      /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo usp /\ ssp_cells m' canary
      /\ rw_cells usegs m' (errno_addr tp) [C4 ev] /\ gs_p st' = gs_p st
      /\ zlen (fst r) <= l
      /\ rw_cells usegs m' dcur [CB (length (fst r)) (to_bytes (fst r)); CB (Z.to_nat l - length (fst r)) jd]
      /\ mf_ptr (snd r) = mf_ptr f /\ mf_fd (snd r) = mf_fd f /\ mf_wr (snd r) = mf_wr f
      /\ rfile_act m' Fp fd 0 (mf_buf (snd r)) (mf_eof (snd r))
      /\ rw_cells usegs m' (bv_unsigned tp + -168) [C4 (wz tid)].

  Lemma fread_loop0 : forall (fuel : nat) (st : GSt) (f : mfile) (l dcur R : Z) (m : mem) (eof : bool)
      (ju jb jd : list byte) (ev ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 q1 : word),
    (Z.to_nat l < fuel)%nat -> 1 <= l -> D <= dcur -> dcur + l = D + n ->
    mf_fd f = fd -> mf_buf f = [] -> mf_eof f = eof ->
    rw_cells usegs m Fp (ffile_cells Fp (wz (if eof then 24 else 8)) R R 0 0 0 fd (wz (-1)) tid (-1)) ->
    rw_cells usegs m (Fp + 232) [CB 8 ju] -> rw_cells usegs m (Fp + 240) [CB 1024 jb] ->
    rw_cells usegs m dcur [CB (Z.to_nat l) jd] ->
    rw_cells usegs m (bv_unsigned tp + -168) [C4 (wz tid)] ->
    stk usegs m lo usp -> rw_cells usegs m (errno_addr tp) [C4 ev] -> mem_inv usegs m -> ssp_cells m canary ->
    q1 = wz 1 ->
    implM usegs (mg_fread_loop fuel f l) st (fr_loop_post0 dcur l f m st)
      (MS (mkR ra' sp gp tp t0 t1 t2 (wz Fp) q1 a0 a1 a2 a3 a4 a5 a6 a7 (wz n) (wz dcur) (wz l) (wz 0) (wz n)
               s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_fread_unlocked + 0xa0)%Z)) fc None m (seg_rom usegs)).
  Proof.
    induction fuel as [|fuel IH]; intros until q1; intros FU L1 DLO DC FFD FB FE FC BU BB DST TID ST ERR MI SSP ->.
    { lia. }
    pose proof SSP as [GOT GUARD]. unfold MgU.P.Layout.got_ssp, MgU.P.Layout.ssp_guard in GOT, GUARD.
    assert (TPv : bv_unsigned tp = (symaddr (Symbols.Ubsan.s_builtin_tls + 0x24)%Z) + 164) by (rewrite TP; unfold MgU.MallocP.RMallocRep.RATP; apply unsigned_lit; lia).
    pose proof LO as LO'; unfold SRF_STACK in LO'.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
    pose proof (munch_refl [(usp - SRF_STACK, usp); (dcur, dcur + l); (Fp, Fp + 1264);
                            (errno_addr tp, errno_addr tp + 4)] m) as MU.
    unfold SRF_STACK in MU.
    pose proof (wmono_refl usegs m) as WM.
    unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK in FC.
    cbn [mg_fread_loop].
    replace (l <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
    rewrite FE.
    destruct eof; cbv beta iota in FC;
      (lazymatch goal with |- implM _ ?c _ _ _ => let c' := eval cbv beta iota in c in change c with c' end).
    - (* F_EOF: __toread gives EOF; unlock; fread returns what it has *)
      apply implM_ret.
      do 2 zstep8.
      carve_frame 16%nat ST.
      lazymatch goal with H : rw_cells _ _ (usp + -16) _ |- _ => rename H into FRT end.
      do 11 zstep8. br_lit.
      do 6 zstep8. br_lit.
      do 8 zstep8.
      do 4 zstep8.
      release_frame FRT ST (bv_unsigned sp).
      zstep8. br_lit.
      zstep8. br_lit. do 2 zstep8.
      lazymatch type of FC with context [C4 (wz (Z.lor ?a ?b))] =>
        replace (wz (Z.lor a b)) with (wz (-1)) in FC by (apply bv_eq; vm_compute; reflexivity) end.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        assert (FCf : rw_cells usegs mm Fp (ffile_cells Fp (wz 24) (Fp + 1264) (Fp + 1264) 0 0 0 fd (wz (-1)) tid (-1)))
          by (unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK; exact FC) end.
      unlock_call FCf FCu.
      do 2 zstep8.
      unfold fr_loop_post0; sys_finish.
      all: try (split; [exact GOT | exact GUARD]).
      all: try reflexivity.
      all: try (unfold zlen; cbn [fst length Z.of_nat]; lia).
      all: try (f_equal; unfold zlen; cbn [fst length Z.of_nat]; lia).
      all: try (rewrite fr_divu1; f_equal; unfold zlen; cbn [fst length Z.of_nat]; lia).
      all: try (cbn [fst length to_bytes map]; rewrite Nat.sub_0_r; apply cb_cons0; exact DST).
      all: try exact ERR.
      all: try exact TID.
      all: cbn [snd]; rewrite FB, FE.
      all: exists (Fp + 1264), ju, jb, [].
      all: split; [lia | split; [unfold zlen; cbn; lia | split]].
      all: [> unfold zlen; cbn [length Z.of_nat]; rewrite Z.add_0_r; exact FCu
          | replace (Fp + 1264 - (Fp + 240)) with 1024 by lia; replace (Fp + 1264 - (Fp + 1264)) with 0 by lia;
            cbn [length to_bytes map Z.to_nat Nat.sub]; apply rbuf_drained; [lia | lia | exact BU | exact BB] ].
    - (* no F_EOF: __toread gives 0, then f->read(f, dest, l) = __stdio_read *)
      apply implM_bind_cps. apply implM_steps.
      do 2 zstep8.
      carve_frame 16%nat ST.
      lazymatch goal with H : rw_cells _ _ (usp + -16) _ |- _ => rename H into FRT end.
      do 11 zstep8. br_lit.
      do 6 zstep8. br_lit.
      do 8 zstep8.
      do 4 zstep8.
      release_frame FRT ST (bv_unsigned sp).
      zstep8. br_lit.
      do 5 zstep8.
      lazymatch type of FC with context [C4 (wz (Z.lor ?a ?b))] =>
        replace (wz (Z.lor a b)) with (wz (-1)) in FC by (apply bv_eq; vm_compute; reflexivity) end.
      apply evt_done; cbv beta.
      lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?mm _) =>
        assert (FCr : rw_cells usegs mm Fp (ffile_cells Fp (wz 8) (Fp + 1264) (Fp + 1264) 0 0 0 fd (wz (-1)) tid (-1)))
          by (unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK; exact FC) end.
      eapply implM_mono.
      { eapply stdio_readF_proof with (lo := lo) (canary := canary) (ju := ju) (jb := jb) (jd := jd) (errv := ev);
          [ exact FFD | exact FD | exact FCr | exact BU | exact BB | exact FB | exact FE | exact DST | lia | lia | lia
          | lia | lia | exact Fp0 | exact FPLO | exact FPR | exact ST | exact LO | exact GLO | exact ERR | exact TP
          | exact MI | split; [exact GOT | exact GUARD] | reflexivity | reflexivity | reflexivity ]. }
      intros [bs f'] s' ms' PO.
      destruct PO as (q0 & q1' & q2 & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & q3 & q4 & q5 & q6 & m2 & ev2 & jd2
                      & -> & A0 & MU2 & WM2 & MI2 & ST2 & SSP2 & ERR2 & GP2 & ZL & DST2 & P1 & P2 & P3 & RA & SHORT).
      subst a0'. cbn [fst snd] in *.
      pose proof (rw_cells_transport usegs _ _ m2 _ _ TID MU2 WM2
                    ltac:(cbn [disjoint_from cells_size csize]; unfold SRF_STACK in *; repeat split; lia)) as TID2.
      replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_fread_unlocked + 0xc0)%Z))) with (wz (symaddr (Symbols.Ubsan.s_fread_unlocked + 0xc0)%Z)) by (apply bv_eq; vm_compute; reflexivity).
      unfold SRF_STACK in MU2.
      pose proof (munch_trans _ _ _ _ MU MU2) as MU3. pose proof (wmono_trans _ _ _ _ WM WM2) as WM3.
      clear MU MU2 WM WM2.
      pose proof SSP2 as [GOT2 GUARD2]. unfold MgU.P.Layout.got_ssp, MgU.P.Layout.ssp_guard in GOT2, GUARD2.
      apply implM_steps.
      zstep8.
      if_cases KZ; zify_cond KZ; change 18446744073709551615 with (Z.ones 64) in KZ;
        rewrite Z.land_ones, Z.mod_small in KZ by (unfold zlen in *; lia).
      + (* read gave 0: unlock, fread returns what it has *)
        destruct bs as [|b0 bs0]; [| unfold zlen in KZ; cbn [length] in KZ; lia].
        zstep8. br_lit. do 2 zstep8.
        destruct RA as (R2 & u2 & j12 & j22 & H12 & H22 & FCa & BCa).
        let T := type of BCa in change (frh T) in BCa.
        unlock_call FCa FCu.
        do 2 zstep8.
        apply evt_done; cbv beta.
        lazymatch goal with |- implM _ ?c _ _ _ =>
          let c' := eval cbn [zlen length Z.of_nat Z.eqb] in c in change c with c' end.
        apply implM_ret.
        unfold frh in BCa.
        pose proof (rw_cells_transport usegs _ _ _ _ _ BCa MUk WMk ltac:(cbn [disjoint_from cells_size csize]; unfold zlen in *; repeat split; lia)) as BCb.
        unfold fr_loop_post0; sys_finish.
        all: try (split; [exact GOT2 | exact GUARD2]).
        all: try reflexivity.
        all: try (unfold zlen; cbn [fst length Z.of_nat]; lia).
        all: try (f_equal; unfold zlen; cbn [fst length Z.of_nat]; lia).
        all: try (rewrite fr_divu1; f_equal; unfold zlen; cbn [fst length Z.of_nat]; lia).
        all: try exact ERR2.
        all: try exact TID2.
        all: try (cbn [fst length to_bytes map] in DST2 |- *; exact DST2).
        all: try (cbn [snd]; exists R2, u2, j12, j22; split; [exact H12 | split; [exact H22 | split; [exact FCu | exact BCb]]]).
        all: try (cbn [snd]; congruence).
      + (* read gave bytes: dest += k, l -= k, loop while l *)
        assert (ZB : 1 <= zlen bs) by (unfold zlen in *; lia).
        do 2 zstep8. zstep8.
        replace (Z.land (zlen bs) 18446744073709551615) with (zlen bs)
          by (change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones, Z.mod_small by (unfold zlen in *; lia);
              reflexivity).
        replace (l + - zlen bs) with (l - zlen bs) by lia.
        if_cases KL; zify_cond KL; try (change 18446744073709551615 with (Z.ones 64) in KL;
          rewrite Z.land_ones, Z.mod_small in KL by (unfold zlen in *; lia)).
        * (* more to read: back to 0x283c4 *)
          apply evt_done; cbv beta.
          replace (zlen bs =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
          lazymatch goal with |- implM _ ?c _ _ _ => let c' := eval cbv beta iota in c in change c with c' end.
          apply implM_bind_cps.
          assert (FB' : mf_buf f' = []) by (apply SHORT; lia).
          rewrite FB' in RA.
          destruct (rfile_act_empty _ Fp fd tid _ ltac:(lia) ltac:(lia) RA) as (R' & ju' & jb' & FC' & BU' & BB').
          change [CB (length bs) (to_bytes bs); CB (Z.to_nat l - length bs) jd2]
            with ([CB (length bs) (to_bytes bs)] ++ [CB (Z.to_nat l - length bs) jd2]) in DST2.
          apply fw_cells_app in DST2 as [DSTa DSTb]. cbn [cells_size csize] in DSTb. rewrite Nat.add_0_r in DSTb.
          change (dcur + Z.of_nat (length bs)) with (dcur + zlen bs) in DSTb.
          replace (Z.to_nat l - length bs)%nat with (Z.to_nat (l - zlen bs)) in DSTb by (unfold zlen in *; lia).
          eapply implM_mono.
          { eapply IH with (ju := ju') (jb := jb') (jd := jd2) (R := R') (ev := ev2);
              [ unfold zlen in *; lia | lia | lia | lia | rewrite P2; exact FFD | exact FB' | reflexivity
              | exact FC' | exact BU' | exact BB' | exact DSTb | exact TID2 | exact ST2 | exact ERR2 | exact MI2
              | exact SSP2 | reflexivity ]. }
          intros [rest f''] s'' ms'' PO2.
          apply implM_ret.
          destruct PO2 as (ra2 & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6
                           & p0 & p1 & p2 & p3 & p4 & p5 & p6 & m3 & ev3 & jd3 & -> & E0 & E2 & E3 & E4 & E5 & E6
                           & EA & MU4 & WM4 & MI3 & ST3 & SSP3 & ERR3 & GP3 & ZL3 & DST3 & P1' & P2' & P3' & RA3 & TID3).
          cbn [fst snd] in *.
          pose proof (rw_cells_transport usegs _ _ m3 _ _ DSTa MU4 WM4
                        ltac:(cbn [disjoint_from cells_size csize]; unfold SRF_STACK, zlen in *; lia)) as DSTa3.
          assert (MU5 : munch [(usp - 96, usp); (dcur, dcur + l); (Fp, Fp + 1264);
                               (errno_addr tp, errno_addr tp + 4)] m m3).
          { eapply munch_trans; [exact MU3 |]. eapply munch_weaken; [| exact MU4].
            unfold SRF_STACK. intros x Hx. cbn [outside] in *. unfold zlen in *.
            destruct Hx as (H1 & H2 & H3 & H4 & _). repeat split; first [exact I | lia]. }
          pose proof (wmono_trans _ _ _ _ WM3 WM4) as WM5.
          pose proof (fr_dest_merge _ _ _ _ _ _ DSTa3 DST3) as DST5.
          assert (ZA : zlen (bs ++ rest) = zlen bs + zlen rest) by (unfold zlen; rewrite length_app; lia).
          unfold fr_loop_post0; sys_finish.
          all: try (cbn [fst]; rewrite ?E3, ?E4, ?EA; f_equal; rewrite ZA; lia).
          all: try (cbn [fst]; rewrite ZA; lia).
          all: try exact ERR3.
          all: try exact TID3.
          all: try (cbn [fst]; replace (Z.to_nat l - length (bs ++ rest))%nat
                                 with (Z.to_nat (l - zlen bs) - length rest)%nat
                                 by (rewrite length_app; unfold zlen in *; lia);
                    exact DST5).
          all: try (cbn [snd]; congruence).
        * (* all read: 0x283f4, the return value nmemb; unlock *)
          do 4 zstep8. br_lit.
          replace (Z.land (Z.land (Z.b2z (1 <? 1) + -1) 18446744073709551615) n) with n
            by (change (Z.land (Z.b2z (1 <? 1) + -1) 18446744073709551615) with (Z.ones 64);
                rewrite Z.land_comm, Z.land_ones, Z.mod_small by lia; reflexivity).
          do 3 zstep8.
          destruct RA as (R2 & u2 & j12 & j22 & H12 & H22 & FCa & BCa).
          let T := type of BCa in change (frh T) in BCa.
          unlock_call FCa FCu.
          do 2 zstep8.
          apply evt_done; cbv beta.
          replace (zlen bs =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
          lazymatch goal with |- implM _ ?c _ _ _ => let c' := eval cbv beta iota in c in change c with c' end.
          destruct fuel as [|fuel0]; [unfold zlen in *; lia |].
          cbn [mg_fread_loop].
          replace (l - zlen bs <=? 0) with true by (symmetry; apply Z.leb_le; lia).
          lazymatch goal with |- implM _ ?c _ _ _ => let c' := eval cbv beta iota in c in change c with c' end.
          apply implM_bind_cps. apply implM_ret. apply evt_done; cbv beta.
          apply implM_ret.
          rewrite app_nil_r.
          unfold frh in BCa.
          pose proof (rw_cells_transport usegs _ _ _ _ _ BCa MUk WMk ltac:(cbn [disjoint_from cells_size csize]; unfold zlen in *; repeat split; lia)) as BCb.
          unfold fr_loop_post0; sys_finish.
          all: try (split; [exact GOT2 | exact GUARD2]).
          all: try reflexivity.
          all: try (cbn [fst]; lia).
          all: try (f_equal; cbn [fst]; lia).
          all: try exact ERR2.
          all: try exact TID2.
          all: try (cbn [fst]; exact DST2).
          all: try (cbn [snd]; exists R2, u2, j12, j22; split; [exact H12 | split; [exact H22 | split; [exact FCu | exact BCb]]]).
          all: try (cbn [snd]; congruence).
  Qed.

End FreadLoop0.

(** [MgU.MgS.Fread.fread_post] with the lock word -1 or 0 and [lock_ok] kept. *)
Definition freadL_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (Fp fd lk D n lo : Z) (canary : word) (f : mfile) (m : mem) (st : GSt)
    : (list Z * mfile) -> GSt -> machine_state -> Prop :=
  fun r st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) (ev : word) (jd : list byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom usegs) /\ a0 = wz (zlen (fst r))
    /\ munch [(bv_unsigned sp - FREAD_STACK, bv_unsigned sp); (D, D + n); (Fp, Fp + 1264);
              (errno_addr tp, errno_addr tp + 4)] m m'
    /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp) /\ ssp_cells m' canary
    /\ rw_cells usegs m' (errno_addr tp) [C4 ev] /\ gs_p st' = gs_p st
    /\ zlen (fst r) <= n
    /\ rw_cells usegs m' D [CB (length (fst r)) (to_bytes (fst r)); CB (Z.to_nat n - length (fst r)) jd]
    /\ mf_ptr (snd r) = mf_ptr f /\ mf_fd (snd r) = mf_fd f /\ mf_wr (snd r) = mf_wr f
    /\ rfile_act m' Fp fd lk (mf_buf (snd r)) (mf_eof (snd r))
    /\ lock_ok m' tp Fp lk.

Section FreadProof0.
  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
            (m0 : mem) (st : GSt) (f : mfile) (Fp fd D n lo tid : Z) (canary errv : word) (jd : list byte).
  Notation usp := (bv_unsigned sp).
  Notation POST := (freadL_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp fd 0 D n lo canary f m0 st).

  Hypothesis FFD : mf_fd f = fd.
  Hypothesis FD : 3 <= fd < 2 ^ 31.
  Hypothesis RF0 : rfile_st m0 Fp fd 0 (mf_buf f) (mf_eof f).
  Hypothesis DST0 : rw_cells usegs m0 D [CB (Z.to_nat n) jd].
  Hypothesis NR : 1 <= n <= 2 ^ 26.
  Hypothesis DSEP : usp <= D.
  Hypothesis DFP : D + n <= Fp \/ Fp + 1264 <= D.
  Hypothesis DTOP : D + n <= 0x800000000000.
  Hypothesis Fp0 : 0 < Fp.
  Hypothesis FPLO : Fp + 1264 <= lo.
  Hypothesis FPR : Fp + 1264 <= 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= Fp.
  Hypothesis ST0 : stk usegs m0 lo usp.
  Hypothesis LO : lo <= usp - FREAD_STACK.
  Hypothesis GLO : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
  Hypothesis ERR : rw_cells usegs m0 (errno_addr tp) [C4 errv].
  Hypothesis TP : tp = wz MgU.MallocP.RMallocRep.RATP.
  Hypothesis MI0 : mem_inv usegs m0.
  Hypothesis SSP0 : ssp_cells m0 canary.
  Hypothesis FPA : Fp mod 8 = 0.
  Hypothesis TID0 : rw_cells usegs m0 (bv_unsigned tp + -168) [C4 (wz tid)].
  Hypothesis TIDR : 0 < tid < 2 ^ 30.

  Lemma fread_from_loop0 : forall (st1 : GSt) (f1 : mfile) (pre : list Z) (k : Z) (m : mem) (R : Z) (eof : bool)
      (ju jb jd1 : list byte) (ev ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 q3 q4 q6 : word),
    zlen pre = k -> 0 <= k < n -> mf_fd f1 = fd -> mf_buf f1 = [] -> mf_eof f1 = eof ->
    mf_ptr f1 = mf_ptr f -> mf_wr f1 = mf_wr f -> gs_p st1 = gs_p st ->
    rw_cells usegs m Fp (ffile_cells Fp (wz (if eof then 24 else 8)) R R 0 0 0 fd (wz (-1)) tid (-1)) ->
    rw_cells usegs m (Fp + 232) [CB 8 ju] -> rw_cells usegs m (Fp + 240) [CB 1024 jb] ->
    rw_cells usegs m D [CB (length pre) (to_bytes pre)] ->
    rw_cells usegs m (D + k) [CB (Z.to_nat (n - k)) jd1] ->
    rw_cells usegs m (usp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    rw_cells usegs m (bv_unsigned tp + -168) [C4 (wz tid)] ->
    stk usegs m lo (usp + -64) -> rw_cells usegs m (errno_addr tp) [C4 ev] -> mem_inv usegs m -> ssp_cells m canary ->
    munch [(usp - 160, usp); (D, D + n); (Fp, Fp + 1264); (errno_addr tp, errno_addr tp + 4)] m0 m ->
    wmono usegs m0 m ->
    q3 = wz (D + k) -> q4 = wz (n - k) -> q6 = wz n ->
    implM usegs (mg_fread_loop (S (Z.to_nat (n - k))) f1 (n - k)) st1
      (fun r s' ms' => implM usegs (mret (pre ++ fst r, snd r)) s' POST ms')
      (MS (mkR ra' (wz (usp + -64)) gp tp t0 t1 t2 (wz Fp) (wz 1) a0 a1 a2 a3 a4 a5 a6 a7 (wz n) q3 q4 (wz 0) q6
               s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_fread_unlocked + 0xa0)%Z)) fc None m (seg_rom usegs)).
  Proof.
    intros until q6.
    intros KP K FFD1 FB1 FE1 P1 P3 GP1 FC BU BB DPRE DST FRR TID ST ERR1 MI SSP MU WM -> -> ->.
    pose proof LO as LO'; unfold FREAD_STACK, SRF_STACK in LO'.
    assert (TPv : bv_unsigned tp = (symaddr (Symbols.Ubsan.s_builtin_tls + 0x24)%Z) + 164) by (rewrite TP; unfold MgU.MallocP.RMallocRep.RATP; apply unsigned_lit; lia).
    assert (Hsp : bv_unsigned (wz (usp + -64)) = usp + -64) by (apply unsigned_lit; lia).
    eapply implM_mono.
    { eapply (fread_loop0 (wz (usp + -64)) gp tp s7 s8 s9 s10 s11 F fc Fp fd D n lo tid canary).
      all: rewrite ?Hsp; unfold SRF_STACK; first [ eassumption | lia | reflexivity ]. }
    intros [rest f'] s' ms' PO.
    destruct PO as (ra2 & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6
                    & p0 & p1 & p2 & p3 & p4 & p5 & p6 & m3 & ev3 & jd3 & -> & E0 & E2 & E3 & E4 & E5 & E6
                    & EA & MU4 & WM4 & MI3 & ST3 & SSP3 & ERR3 & GP3 & ZL3 & DST3 & P1' & P2' & P3' & RA3 & TID3).
    cbn [fst snd] in *. subst p0 p2 p3 p4 p5 p6 b0.
    rewrite Hsp in MU4, ST3. unfold SRF_STACK in MU4.
    pose proof SSP3 as [GOT3 GUARD3]. unfold MgU.P.Layout.got_ssp, MgU.P.Layout.ssp_guard in GOT3, GUARD3.
    pose proof (rw_cells_transport usegs _ _ m3 _ _ FRR MU4 WM4
                  ltac:(cbn [disjoint_from cells_size csize]; unfold zlen in *; lia)) as FRR3.
    pose proof (rw_cells_transport usegs _ _ m3 _ _ DPRE MU4 WM4
                  ltac:(cbn [disjoint_from cells_size csize]; unfold zlen in *; lia)) as DPRE3.
    assert (MU5 : munch [(usp - 160, usp); (D, D + n); (Fp, Fp + 1264); (errno_addr tp, errno_addr tp + 4)] m0 m3).
    { eapply munch_trans; [exact MU |]. eapply munch_weaken; [| exact MU4].
      intros x Hx. cbn [outside] in *. unfold zlen in *.
      destruct Hx as (Hx1 & Hx2 & Hx3 & Hx4 & _). repeat split; first [exact I | lia]. }
    pose proof (wmono_trans _ _ _ _ WM WM4) as WM5.
    clear MU MU4 WM WM4.
    rewrite <- KP in DST3.
    pose proof (fr_dest_merge _ _ _ _ _ _ DPRE3 DST3) as DST5.
    apply implM_ret.
    (* fread's epilogue *)
    do 10 zstep8.
    release_frame FRR3 ST3 (bv_unsigned sp).
    assert (ZA : zlen (pre ++ rest) = zlen pre + zlen rest) by (unfold zlen; rewrite length_app; lia).
    unfold freadL_post; sys_finish.
    all: try (split; [exact GOT3 | exact GUARD3]).
    all: try (cbn [fst]; rewrite ZA; lia).
    all: try (f_equal; cbn [fst]; rewrite ZA; lia).
    all: try exact ERR3.
    all: try (cbn [fst]; replace (Z.to_nat n - length (pre ++ rest))%nat
                           with (Z.to_nat (n - zlen pre) - length rest)%nat
                           by (rewrite length_app; unfold zlen in *; lia);
              exact DST5).
    all: try (cbn [snd]; congruence).
    all: try (right; split; [reflexivity | split; [exact FPA | exists tid; split; [exact TID3 | exact TIDR]]]).
  Qed.

  (** __lockfile at fread's entry: the FILE's lock 0 becomes tid; FC is the head unfolded again. *)
  Local Ltac fr_lock FC cs :=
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

  Lemma fread_main0 : forall (t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    implM usegs (mg_fread f n) st POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz 1) (wz n) (wz Fp) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6) F (wz (symaddr Symbols.Ubsan.s_fread)) fc None m0 (seg_rom usegs)).
  Proof.
    intros until t6.
    pose proof SSP0 as [GOT GUARD]. unfold MgU.P.Layout.got_ssp, MgU.P.Layout.ssp_guard in GOT, GUARD.
    assert (TPv : bv_unsigned tp = (symaddr (Symbols.Ubsan.s_builtin_tls + 0x24)%Z) + 164) by (rewrite TP; unfold MgU.MallocP.RMallocRep.RATP; apply unsigned_lit; lia).
    pose proof LO as LO'; unfold FREAD_STACK, SRF_STACK in LO'.
    pose proof (munch_refl [(usp - 160, usp); (D, D + n); (Fp, Fp + 1264); (errno_addr tp, errno_addr tp + 4)] m0)
      as MU.
    pose proof (wmono_refl usegs m0) as WM.
    pose proof ST0 as ST; pose proof MI0 as MI; pose proof ERR as ERRs; pose proof DST0 as DST; pose proof TID0 as TID.
    unfold mg_fread.
    carve_frame 64%nat ST.
    lazymatch goal with H : rw_cells _ _ (usp + -64) _ |- _ => rename H into FRR end.
    destruct RF0 as [(Eb & Ee & FC & jk0 & BJ) | RA].
    - (* fresh FILE: nothing buffered *)
      rewrite Eb.
      unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK in FC.
      destruct (rbuf_fresh_split _ _ _ BJ) as (ju & jb & BU & BB).
      replace (Z.min (zlen []) n) with 0 by (unfold zlen; cbn; lia).
      apply implM_bind_cps. apply implM_steps.
      do 15 zstep8. br_lit. do 2 zstep8.
      fr_lock FC (ffile_cells Fp (wz 8) 0 0 0 0 0 fd (wz 0) 0 (-1)).
      do 10 zstep8. br_lit. do 2 zstep8.
      rewrite Z.mul_1_r.
      if_cases KN; zify_cond KN; try (change 18446744073709551615 with (Z.ones 64) in KN;
          rewrite Z.land_ones, Z.mod_small in KN by lia); [| exfalso; lia].
      try lazymatch type of FC with context [C4 (wz (Z.lor ?a ?b))] =>
        replace (wz (Z.lor a b)) with (wz (-1)) in FC by (apply bv_eq; vm_compute; reflexivity) end.
      apply evt_done; cbv beta.
      eapply implM_mono.
      { eapply (fread_from_loop0 st (mf_with_buf (skipn (Z.to_nat 0) []) f) [] 0 _ 0 false ju jb jd);
          first [ reflexivity | lia | exact FFD | exact Ee | exact FC | exact BU | exact BB
                | (apply cb_empty; lia) | (replace (D + 0) with D by lia; replace (n - 0) with n by lia; exact DST)
                | eassumption | (split; [exact GOT | exact GUARD]) | (f_equal; lia) ]. }
      intros [rest f'] s' ms' H. exact H.
    - (* a FILE after a read: [b] unread at rpos *)
      destruct (mf_buf f) as [|x b'] eqn:EB.
      + (* nothing unread *)
        destruct (rfile_act_empty _ Fp fd 0 _ ltac:(lia) ltac:(lia) RA) as (R & ju & jb & FC & BU & BB).
        unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK in FC.
        replace (Z.min (zlen []) n) with 0 by (unfold zlen; cbn; lia).
        apply implM_bind_cps. apply implM_steps.
        do 15 zstep8. br_lit. do 2 zstep8.
        fr_lock FC (ffile_cells Fp (wz (if mf_eof f then 24 else 8)) R R 0 0 0 fd (wz (-1)) 0 (-1)).
        do 10 zstep8. br_lit. do 2 zstep8.
        rewrite Z.mul_1_r.
        if_cases KN; zify_cond KN; try (change 18446744073709551615 with (Z.ones 64) in KN;
            rewrite Z.land_ones, Z.mod_small in KN by lia); [| exfalso; lia].
        try lazymatch type of FC with context [C4 (wz (Z.lor ?a ?b))] =>
          replace (wz (Z.lor a b)) with (wz (-1)) in FC by (apply bv_eq; vm_compute; reflexivity) end.
        apply evt_done; cbv beta.
        eapply implM_mono.
        { eapply (fread_from_loop0 st (mf_with_buf (skipn (Z.to_nat 0) []) f) [] 0 _ R (mf_eof f) ju jb jd);
            first [ reflexivity | lia | exact FFD | exact FC | exact BU | exact BB
                  | (apply cb_empty; lia) | (replace (D + 0) with D by lia; replace (n - 0) with n by lia; exact DST)
                  | eassumption | (split; [exact GOT | exact GUARD]) | (f_equal; lia) ]. }
        intros [rest f'] s' ms' H. exact H.
      + (* bytes unread: memcpy min(|b|, n) of them *)
        remember (x :: b') as b eqn:Eb.
        assert (LB : 1 <= zlen b) by (subst b; unfold zlen; cbn [length]; lia).
        destruct RA as (R & u & j1 & j2 & H1 & H2 & FC & BC).
        destruct (rbuf_parts _ _ _ _ _ _ _ H1 H2 BC) as (BU & BJ1 & BB3 & BJ2). clear BC.
        assert (H2z : R + Z.of_nat (length b) <= Fp + 1264) by (unfold zlen in H2; lia).
        assert (LBz : 1 <= Z.of_nat (length b)) by (unfold zlen in LB; lia).
        assert (ZBz : zlen b = Z.of_nat (length b)) by reflexivity.
        unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK in FC.
        apply implM_bind_cps. apply implM_steps.
        do 15 zstep8. br_lit. do 2 zstep8.
        fr_lock FC (ffile_cells Fp (wz (if mf_eof f then 24 else 8)) R (R + zlen b) 0 0 0 fd (wz (-1)) 0 (-1)).
        do 10 zstep8.
        if_cases KB; zify_cond KB; kfix KB; [exfalso; unfold zlen in *; lia |].
        zstep8.
        replace (R + zlen b + - R) with (zlen b) by lia.
        zstep8.
        rewrite Z.mul_1_r.
        if_cases KL; zify_cond KL; kfix KL.
        * (* |b| < n: all of b, then the loop *)
          replace (Z.min (zlen b) n) with (zlen b) by lia.
          assert (EP : firstn (Z.to_nat (zlen b)) b = b) by (unfold zlen; rewrite Nat2Z.id; apply firstn_all).
          assert (ES : skipn (Z.to_nat (zlen b)) b = []) by (unfold zlen; rewrite Nat2Z.id; apply skipn_all).
          rewrite EP, ES.
          pose proof (cb_len _ _ _ _ DST) as LJ.
          replace (Z.to_nat n) with (length b + (Z.to_nat n - length b))%nat in DST by (unfold zlen in *; lia).
          replace (Z.to_nat n) with (length b + (Z.to_nat n - length b))%nat in LJ by (unfold zlen in *; lia).
          destruct (cb_split2 _ _ _ _ _ DST LJ) as [DSTa DSTb].
          do 3 zstep8.
          eapply evt_cut;
            [ eapply MgU.P.F_fwritex_gen.memcpy_callw with (src := to_bytes b) (junk := firstn (length b) jd);
              [ exact (cb_bytes _ _ _ _ BB3) | unfold to_bytes, zlen; rewrite length_map, Nat2Z.id; reflexivity
              | unfold zlen; rewrite Nat2Z.id; exact DSTa | unfold zlen in *; lia | unfold zlen in *; lia | lia | lia
              | assumption ]
            | ].
          intros msc (c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & c8 & c9 & c10 & c11 & c12 & c13 & mc & ->
                      & MUc & WMc & MIc & DSTc & SRCc).
          lazymatch type of MUc with munch _ ?mm ?mm' => transport_after_call usegs mm mm' MUc WMc end.
          try clear MUc WMc.
          replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_fread_unlocked + 0x88)%Z))) with (wz (symaddr (Symbols.Ubsan.s_fread_unlocked + 0x88)%Z)) by (apply bv_eq; vm_compute; reflexivity).
          do 6 zstep8.
          if_cases KZ; zify_cond KZ; kfix KZ; [exfalso; lia |].
          try lazymatch type of FC with context [C4 (wz (Z.lor ?a ?b))] =>
            replace (wz (Z.lor a b)) with (wz (-1)) in FC by (apply bv_eq; vm_compute; reflexivity) end.
          apply evt_done; cbv beta.
          eapply implM_mono.
          { eapply (fread_from_loop0 st (mf_with_buf [] f) b (zlen b) _ (R + zlen b) (mf_eof f) u
                                     (j1 ++ to_bytes b ++ j2) (skipn (length b) jd));
              first [ reflexivity | lia | exact FFD | exact FC | exact BU
                    | exact (rbuf_merge _ _ _ _ _ _ H1 H2 BJ1 BB3 BJ2)
                    | (unfold zlen in DSTc; rewrite Nat2Z.id in DSTc; exact DSTc)
                    | (replace (D + zlen b) with (D + Z.of_nat (length b)) by reflexivity;
                       replace (Z.to_nat (n - zlen b)) with (Z.to_nat n - length b)%nat by (unfold zlen in *; lia);
                       exact DSTb)
                    | eassumption | (split; [exact GOT | exact GUARD]) | (f_equal; lia) ]. }
          intros [rest f'] s' ms' H. exact H.
        * (* |b| >= n: n bytes of b, nothing more read; unlock *)
          zstep8.
          replace (Z.min (zlen b) n) with n by lia.
          do 3 zstep8.
          pose proof (cb_bytes _ _ _ _ BB3) as SRB.
          rewrite <- (firstn_skipn (Z.to_nat n) (to_bytes b)) in SRB.
          apply bytes_at_app in SRB as [SRB _].
          eapply evt_cut;
            [ eapply MgU.P.F_fwritex_gen.memcpy_callw with (src := firstn (Z.to_nat n) (to_bytes b)) (junk := jd);
              [ exact SRB | rewrite length_firstn; unfold to_bytes; rewrite length_map; lia
              | exact DST | lia | lia | lia | lia | assumption ]
            | ].
          intros msc (c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & c8 & c9 & c10 & c11 & c12 & c13 & mc & ->
                      & MUc & WMc & MIc & DSTc & SRCc).
          lazymatch type of MUc with munch _ ?mm ?mm' => transport_after_call usegs mm mm' MUc WMc end.
          try clear MUc WMc.
          replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_fread_unlocked + 0x88)%Z))) with (wz (symaddr (Symbols.Ubsan.s_fread_unlocked + 0x88)%Z)) by (apply bv_eq; vm_compute; reflexivity).
          do 6 zstep8.
          if_cases KZ; zify_cond KZ; kfix KZ; [| exfalso; lia].
          do 4 zstep8. br_lit.
          replace (Z.land (Z.land (Z.b2z (1 <? 1) + -1) 18446744073709551615) n) with n
            by (change (Z.land (Z.b2z (1 <? 1) + -1) 18446744073709551615) with (Z.ones 64);
                rewrite Z.land_comm, Z.land_ones, Z.mod_small by lia; reflexivity).
          do 3 zstep8.
          try lazymatch type of FC with context [C4 (wz (Z.lor ?a ?b))] =>
            replace (wz (Z.lor a b)) with (wz (-1)) in FC by (apply bv_eq; vm_compute; reflexivity) end.
          lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
            assert (FCf : rw_cells usegs mm Fp
                      (ffile_cells Fp (wz (if mf_eof f then 24 else 8)) (R + n) (R + zlen b) 0 0 0 fd (wz (-1)) tid (-1)))
              by (unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK; exact FC) end.
          unlock_call FCf FCu.
          do 2 zstep8.
          (* fread's epilogue *)
          do 10 zstep8.
          release_frame FRR ST (bv_unsigned sp).
          apply evt_done; cbv beta.
          cbn [mg_fread_loop].
          replace (n - n <=? 0) with true by (symmetry; apply Z.leb_le; lia).
          lazymatch goal with |- implM _ ?c _ _ _ => let c' := eval cbv beta iota in c in change c with c' end.
          apply implM_ret. apply evt_done; cbv beta.
          apply implM_ret.
          rewrite app_nil_r.
          pose proof (rbuf_advance _ _ _ _ _ _ _ (Z.to_nat n) H1 H2 ltac:(unfold zlen in *; lia) BU BJ1 BB3 BJ2) as BCn.
          rewrite Z2Nat.id in BCn by lia.
          unfold freadL_post; sys_finish.
          all: try (split; [exact GOT | exact GUARD]).
          all: try reflexivity.
          all: try (f_equal; cbn [fst]; unfold zlen; rewrite length_firstn; lia).
          all: try (cbn [fst]; unfold zlen; rewrite length_firstn; lia).
          all: try exact ERRs.
          all: try (right; split; [reflexivity | split; [exact FPA | exists tid; split; [eassumption | exact TIDR]]]).
          all: try (cbn [fst]; replace (length (firstn (Z.to_nat n) b)) with (Z.to_nat n)
                                 by (rewrite length_firstn; unfold zlen in *; lia);
                    rewrite Nat.sub_diag; unfold to_bytes; rewrite <- sr_firstn_map; apply cb_snoc0; exact DSTc).
          all: try eassumption.
          all: cbn [snd mf_buf mf_eof mf_with_buf].
          all: exists (R + n), u, (j1 ++ firstn (Z.to_nat n) (to_bytes b)), j2.
          all: split; [lia | split; [unfold zlen in *; rewrite length_skipn; lia | split]].
          all: [> replace (R + n + zlen (skipn (Z.to_nat n) b)) with (R + zlen b)
                    by (unfold zlen in *; rewrite length_skipn; lia);
                  exact FCu
              | exact BCn ].
  Qed.

End FreadProof0.

(** fread(dest, 1, n, f) on a read FILE whose lock word is -1 or 0 ([lock_ok]), 1 <= n. *)
Definition freadL_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : GSt) (f : mfile) (Fp fd lk D n lo : Z)
         (canary errv : word) (jd : list byte),
    mf_fd f = fd -> 3 <= fd < 2 ^ 31 -> rfile_st m Fp fd lk (mf_buf f) (mf_eof f) -> lock_ok m tp Fp lk ->
    rw_cells usegs m D [CB (Z.to_nat n) jd] -> 1 <= n <= 2 ^ 26 ->
    bv_unsigned sp <= D -> (D + n <= Fp \/ Fp + 1264 <= D) -> D + n <= 0x800000000000 ->
    0 < Fp -> Fp + 1264 <= lo -> (Fp + 1264 <= 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= Fp) ->
    stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - FREAD_STACK -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo ->
    rw_cells usegs m (errno_addr tp) [C4 errv] -> tp = wz MgU.MallocP.RMallocRep.RATP -> mem_inv usegs m -> ssp_cells m canary ->
    a0 = wz D -> a1 = wz 1 -> a2 = wz n -> a3 = wz Fp ->
    implM usegs (mg_fread f n) st
      (freadL_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp fd lk D n lo canary f m st)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr Symbols.Ubsan.s_fread)) fc None m (seg_rom usegs)).

Theorem freadL_proof : freadL_stmt.
Proof.
  unfold freadL_stmt. intros until jd.
  intros FFD FD RF LK DST NR DSEP DFP DTOP Fp0 FPLO FPR ST LO GLO ERR TP MI SSP -> -> -> ->.
  destruct LK as [-> | (-> & FPA & tid & TID & TIDR)].
  - eapply implM_mono; [eapply fread_proof; eassumption || reflexivity |].
    intros r s' ms' (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & ev'
                     & jd' & -> & A0' & MU' & WM' & MI' & ST' & SSP' & ERR' & GP' & ZL' & DST' & P1' & P2' & P3' & RA').
    exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m', ev', jd'.
    repeat (split; [eassumption || reflexivity |]). left; reflexivity.
  - eapply fread_main0; eassumption.
Qed.

End WithCeiling.
