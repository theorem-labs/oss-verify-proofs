(*                           (                 ): D17b/DUAU/Tr2/Sp/A_tr_S0.v = the r2 ASan+UBSan walk of S0, the summary, after
   the 11-15 both text D17b/Both/DUA/Sp/A_tr_S0.v (                     , md5         , replay 0), same lemma names, cut at
   the two calls into the program's stdio. THE AU CODE (           's dis/target_run.rel.dis), by symbol + offset:
     ms   target_run+0x3ba4  li a2,16 ; ld a0,400(s1) ; li a1,0 ; jal __asan_memset     (V.arena = V.live = 0)
          target_run+0x3bb4  30 x sb zero,k(s7), k = 158 .. 187 (in the AU order)     (the line buffer unpoisoned)
     snp  target_run+0x3c2c  the eight counters, snprintf(line, 240, .str.1, .str.2, rep, ...), r > 0,
                             n := min(r, 239), stdout through its .got slot (shadow-checked with s3 = SHB), fwrite's call
     ps   target_run+0x3cc4  li a0,-8 ; 30 x sb a0,k(s7)                               (the line buffer poisoned back)
   r2 changes against the 11-15 both walk, forced by the AU code and the AU frame (ASpInv.fkprivA, ASpFrame's slots):
   - &V.arena comes from the slot ta_varena (s1 + 400), not from s6; the line from ta_line (s1 + 376), rep from ta_rep
     (s1 + 432) (11-15: s6, 248, 296); no `ld s8,136(s1)` after snprintf (AU s8 = 1 throughout);
   - the line is F + 1264 and its shadow run starts at shadow_of F + 141 (11-15: F + 816, + 85): stores at 158 .. 187;
   - the stdout shadow test reads s3 (= ShadowA.SHB, the free word x19 pinned by frag_S0_stmtA); stdout's .got slot is
     ArmStmtA.A_GOT_STDOUT = AddrAU.a_dsl_vnote_v_4 (checked: target_run+0x3c9c's auipc / ld reach it) and its datum
     AddrAU.d_stdout; the strings are AddrAU.d_dsl____str__1 / __2 (11-15:         /        );
   - RETARGET (strings BY CONTENT,                 relabel rule 2;            's check       ): the format is
     AddrAU.d_dsl____str__1 = the summary format (DUAU/Tr2/PenvA.A_SPINE_STRS row 1: removelast Printf_fmts.FMT_summary)
     and the first argument AddrAU.d_dsl____str__2 = "zlib" (PenvA row 2: [122; 108; 105; 98]); PenvA's rows were
     checked byte by byte against the AU pin (                                 ); target_run+0x3c60 / +0x3c64 load
     exactly these two (.str.1, .str.2 in the listing). 11-15:         /        , the same two strings;
   - __asan_memset is the AU site sites/au/memsetA_spec_r2 (a Section Hypothesis, R3), as the AU A_tr_E0a;
   - the register file is r2's (A_tr_J.lregs0 over SP GP SPE S1 V FB; free words x18 x19 x20 x22 x25). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StdioFilesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_tr_J.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpKit ASpKitB A_hclearA ASpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require memsetA_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import StdioFiles Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeSnp6a CalleeFw6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_snpkit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_s0kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition A_TR_SUM1 : Z := AddrAU.f_target_run + 0x3ba4.
Definition A_TR_SARG : Z := AddrAU.f_target_run + 0x3c2c.    (** after the unpoison stores *)
Definition A_TR_FWR : Z := AddrAU.f_target_run + 0x3cc4.     (** fwrite's return *)
Definition A_TR_RES : Z := AddrAU.f_target_run + 0x3d40.     (** the end of the repeat (frag RE; A_tr_RE.A_TR_RE0) *)

(** the fake frame's shadow from +141: the middle redzone f2 x17, the line (30 bytes, [v]), the right redzone f3 x8 *)
Definition shl_cells (v : Z) : list cell := map (fun x => C1 (Z_to_bv 8 x)) (repeat 0xf2 17 ++ repeat v 30 ++ repeat 0xf3 8).

(** what the memset part writes: V.arena / V.live, memset's stack window and its shadow, the line's 30 shadow bytes *)
Definition s0ms_ws (V SP FB : Z) : list (Z * Z) :=
  [(V + 176, V + 192); (SP - 4096, SP);
   (shadow_of (SP - 4096), shadow_of (SP - 4096) + Z.of_nat (nshz (SP - 4096) 4096)); (shadow_of FB + 158, shadow_of FB + 188)].

Section TrS0.
  Context {rc : runConstT}.
  Hypothesis MSET : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.memsetA_spec_r2.memsetA_spec_r2_stmt.

  Lemma A_tr_S0_ms : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (Q : machine_state -> Prop) (SP GP SPE S1 V FB : Z) (junk : list byte)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    SP <= S1 -> S1 + 440 <= 2^47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S1 440 ->
    rw_cells psegs m (S1 + 400) [C8 (Z_to_bv 64 (V + 176))] ->
    AddrAU.img_hi <= V -> V + 648 <= 2^47 ->
    rw_cells psegs m (V + 176) [CB 16 junk] -> shz psegs m (V + 176) 16 ->
    Callee6a.asan_win m (V + 176) 16 ->
    AddrAU.img_hi <= shadow_of FB -> shadow_of FB + 196 <= 2^47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of FB + 141) 55 ->
    rw_cells psegs m (shadow_of FB + 141) (shl_cells 0xf8) ->
    (shadow_of FB + 196 <= shadow_of (SP - 4096) \/ shadow_of (SP - 4096) + Z.of_nat (nshz (SP - 4096) 4096) <= shadow_of FB + 141) ->
    (shadow_of FB + 196 <= SP - 4096 \/ SP <= shadow_of FB + 141) -> (shadow_of FB + 196 <= V + 176 \/ V + 192 <= shadow_of FB + 141) ->
    V + 648 <= SP - 4096 -> shadow_of FB + 196 <= S1 ->
    RtCellsA.rt_cellsA m -> mem_inv psegs m ->
    HIGHMEM_LO <= SP - 4096 -> SP <= 2^47 -> stk_shz0 psegs m SP 4096 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m (SP - 4096) 4096 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (SP - 4096) 4096 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (V + 176) 16 ->
    CalleeF6a.win_shad_rng RNG (V + 176) 16 ->
    (forall (m' : word -> option byte) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       rw_cells psegs m' (V + 176) [CB 16 (repeat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.ms_bb 0) 16)] ->
       rw_cells psegs m' (shadow_of FB + 141) (shl_cells 0) ->
       munch (s0ms_ws V SP FB) m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk_shz0 psegs m' SP 4096 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
         (MS (lregs0 SP GP SPE S1 V FB y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x22 x25 y28 y29 y30 y31)
             F (Z_to_bv 64 A_TR_SARG) fc None m' (seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (lregs0 SP GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
          F (Z_to_bv 64 A_TR_SUM1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SS1 S1B RS SLV VI VB CJ SZJ AWJ SHI SHB' RSH SHL D1 D2 D3 D4 D5 RT MI HSP SPB SZS MAPS RIMG RSTK RV WSR K.
    unfold lregs0 in *. pose proof (@ATOP_lo rc) as AL. unfold HIGHMEM_LO in HSP.
    pose proof (munch_refl (s0ms_ws V SP FB) m) as MU. pose proof (wmono_refl psegs m) as WM.
    unfold A_TR_SUM1, A_TR_SARG, s0ms_ws in *. unfold shl_cells in SHL. cbn [map repeat app] in SHL.
    (* li a2,16 ; ld a0,400(s1) ; li a1,0 ; jal __asan_memset *)
    zstep. zstep. zstep. zstep.
    call (MSET RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ SP (V + 176) 0 16 junk).
    all: lazymatch goal with
         | |- _ = _ => reflexivity
         | |- 0 < _ -> shz _ _ _ _ /\ _ => intros _; split; [exact SZJ| exact AWJ]
         | |- 0 < _ -> _ => intros _; exact WSR
         | |- rw_cells _ _ _ _ => exact CJ
         | |- RtCellsA.rt_cellsA _ => exact RT
         | |- mem_inv _ _ => eassumption
         | |- stk_shz0 _ _ _ _ => exact SZS
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped _ _ _ => exact MAPS
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng _ _ _ => first [exact RIMG| exact RSTK| exact RV]
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ _ => idtac
         | |- ?G => first [ (unfold HIGHMEM_LO; lia) | lia | (idtac "UNSOLVED" G; fail 1) ]
         end.
    clear SZS.
    (* 30 x sb zero,k(s7) over the line's shadow *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
      pose proof (munch_refl [(shadow_of FB + 158, shadow_of FB + 188)] m1) as MUs end.
    (*      one sentence per store (a `do 30 zstep` sentence was 5.35 s u) *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with H : stk_shz0 psegs _ SP 4096 |- _ =>
      assert (SZE := ASpPres.shz0_munchA _ _ _ _ _ H MUs ltac:(cbn [disjoint_from]; lia)) end.
    eapply K; eassumption.
  Qed.

  Hypothesis SNPN : SN.snprintf_run6a.

  (** target_run+0x3c2c .. fwrite's entry: the eight counters, the five stack words, snprintf(line, 240, .str.1, .str.2,
      rep, ...), r > 0, n := min(r, 239), stdout through its .got slot (shadow-checked with s3 = SHB), fwrite(line, 1, n,
      stdout) *)
  Lemma A_tr_S0_snp : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (Q : machine_state -> Prop) (SP GP SPE S1 V FB lo D rep : Z)
      (w80 w88 w96 w104 w120 w128 w144 w160 : word) (junk : list byte) (fmt o : list Z) (args : list PL.parg)
      (ps : list (list Z)) (canary : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x25 x28 x29 x30 x31 : word),
    (* the stack *)
    KHIGH <= lo -> lo <= SP - 48 - SN.SNP6A_STK -> SP <= S1 -> S1 + 440 <= 2^47 ->
    stk psegs m lo SP -> stk_shz0 psegs m (SP - 48) SN.SNP6A_STK ->
    Callee6a.asan_win m (SP - 48 - SN.SNP6A_STK) SN.SNP6A_STK ->
    (* the slots and the counters *)
    rw_cells psegs m (S1 + 376) [C8 (Z_to_bv 64 D)] -> rw_cells psegs m (S1 + 432) [C8 (Z_to_bv 64 rep)] ->
    rw_cells psegs m (V + 80) [C8 w80] -> rw_cells psegs m (V + 88) [C8 w88] -> rw_cells psegs m (V + 96) [C8 w96] ->
    rw_cells psegs m (V + 104) [C8 w104] -> rw_cells psegs m (V + 120) [C8 w120] -> rw_cells psegs m (V + 128) [C8 w128] ->
    rw_cells psegs m (V + 144) [C8 w144] -> rw_cells psegs m (V + 160) [C8 w160] ->
    (* the line *)
    AddrAU.img_hi <= D -> rw_cells psegs m D [CB 240 junk] -> shz psegs m D 240 -> Callee6a.asan_win m D 240 ->
    (D + 240 <= lo \/ SP <= D) -> (D + 240 <= S1 \/ S1 + 440 <= D) ->
    (* the format and the arguments *)
    SN.astr_ok RNG m AddrAU.d_dsl____str__1 fmt -> PL.pass1_ok (fmt ++ [0]) = true -> SN.pfx_ok RNG m ->
    PL.printf_pieces (fmt ++ [0]) args = Some (ps, zlength o) -> concat ps = o -> 1 <= zlength o < 2^31 ->
    PL.fp_calls (length (fmt ++ [0])) (fmt ++ [0]) args = [] ->
    SN.aargs_ok RNG m ([Z_to_bv 64 AddrAU.d_dsl____str__2; Z_to_bv 64 rep; w80; w88; w96] ++ [w104; w120; w128; w144; w160]) args ->
    (* stdout's pointer: the .got slot (ArmStmtA.A_GOT_STDOUT), the stdout const, its shadow byte *)
    rw_cells psegs m AddrAU.a_dsl_vnote_v_4 [C8 (Z_to_bv 64 AddrAU.d_stdout)] ->
    rw_cells psegs m AddrAU.d_stdout [C8 (Z_to_bv 64 StdioFilesA.RSTDOUT)] ->
    u8ro psegs m (shadow_of AddrAU.d_stdout) [Z_to_bv 8 0] ->
    (* the runtime *)
    ssp_cells m canary -> mem_inv psegs m -> ashenv m -> frm0 fc ->
    (* the footprint *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (SP - lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S1 440 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (V + 80) 88 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG D 240 ->
    CalleeF6a.win_shad_rng RNG D 240 -> CalleeF6a.win_shad_rng RNG (SP - 48 - SN.SNP6A_STK) SN.SNP6A_STK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of AddrAU.d_stdout) 1 ->
    (forall (m' : word -> option byte) (Ft : bvmap 5 word) (fc' : bv 32) (junk' : list byte)
            (y5 y6 y7 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       rw_cells psegs m' D [CB (Z.to_nat (Z.min (zlength o) 239)) (zb (firstn (Z.to_nat (Z.min (zlength o) 239)) o));
                            CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (239 - Z.min (zlength o) 239)) junk'] ->
       munch [(lo, SP); (D, D + 240)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo SP ->
       ssp_cells m' canary -> frm0 fc' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
         (MS (lregs0 SP GP SPE S1 V FB (Z_to_bv 64 A_TR_FWR) y5 y6 y7 (Z_to_bv 64 D) (Z_to_bv 64 1)
                     (Z_to_bv 64 (Z.min (zlength o) 239)) (Z_to_bv 64 StdioFilesA.RSTDOUT) y14 y15 y16 y17 x18 (Z_to_bv 64 SHB) x20 x22 x25
                     y28 y29 y30 y31)
             Ft (Z_to_bv 64 CalleeFw6a.A6A_FWRITE_TR) fc' None m' (seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (lregs0 SP GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 SHB) x20 x22 x25 x28 x29 x30 x31)
          F (Z_to_bv 64 A_TR_SARG) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros KLO LOS SS1 S1B ST SZS AWS C376 C432 V80 V88 V96 V104 V120 V128 V144 V160
      DI CJ SZD AWD DLO DS1 FMT P1 PFX PP CC LO FPC AA GOT SOC SHO SSP MI ASH FRM RSTK RS RV RIMG RD WSD WSS RSHO K.
    unfold lregs0 in *. pose proof (@ATOP_lo rc) as AL. unfold KHIGH in KLO.
    assert (SPB : SP < 2^47) by (destruct ST as (_ & ? & _); lia).
    assert (LOS' : lo + 16528 <= SP) by (unfold SN.SNP6A_STK, SN.VSN6A_STK in LOS; lia).
    assert (DSH : D + 240 <= shadow_of AddrAU.d_stdout \/ shadow_of AddrAU.d_stdout + 1 <= D).
    { destruct AWD as (AMR & _). pose proof (shadow_apart_or AddrAU.d_stdout 8 D 248 AddrAU.d_stdout) as H.
      unfold amem_rng, SHB in *. lia. }
    (* the stores' disjointness checks (lia) cannot unfold shadow_of: give them stdout's shadow address as the value the
       kernel computes (no literal in the text,    ) *)
    let k := eval vm_compute in (shadow_of AddrAU.d_stdout) in
      change (shadow_of AddrAU.d_stdout) with k in SHO, RSHO, DSH.
    pose proof (munch_refl [(lo, SP); (D, D + 240)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (munch_refl [(SP - 48, SP)] m) as MUs.
    unfold A_TR_SARG, A_TR_FWR in *.
    (* eight loads from V *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* add sp,-48 ; sd a1,32(sp) ; auipc ; auipc ; li a1,240 ; add a2 ; add a3 ; 4 x sd ; ld a0 = line ; ld a4 = rep ; jal *)
    zstep. carve_frame 48%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* snprintf's premises at the memory after the five stack stores *)
    assert (DB : 0 <= D /\ D + 248 <= 2^47) by (destruct AWD as (AMR & _); unfold amem_rng, SHB, HIGHMEM_LO in AMR; lia).
    assert (HAs : ASpKit.win_amem [(SP - 48, SP)]) by (repeat constructor; cbn; unfold amem_rng, SHB, HIGHMEM_LO; lia).
    assert (HIn : ASpKit.win_in HIGHMEM_LO (2^47) [(SP - 48, SP)]) by (repeat constructor; cbn; unfold HIGHMEM_LO; lia).
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (SZDc : shz psegs mc D 240) by (eapply ASpKitB.shz_munch_band; [exact SZD| exact MUs| exact HAs| lia| lia| lia]);
      assert (SZSc : stk_shz0 psegs mc (SP - 48) SN.SNP6A_STK)
        by (unfold stk_shz0 in *; eapply ASpKit.shz0_munch_band; [exact SZS| exact MUs| exact HAs| ..];
            unfold SN.SNP6A_STK, SN.VSN6A_STK; lia);
      assert (AWDc : Callee6a.asan_win mc D 240)
        by (destruct AWD as (A1 & A2 & RLO & RHI & A3 & A4 & A5 & A6 & A7); split; [exact A1|]; split; [exact A2|];
            exists RLO, RHI; repeat (split; [assumption|]);
            change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in *; unfold shw in *;
            eapply wr_at_transport; [exact A7| exact WM]);
      assert (AWSc : Callee6a.asan_win mc (SP - 48 - SN.SNP6A_STK) SN.SNP6A_STK)
        by (destruct AWS as (A1 & A2 & RLO & RHI & A3 & A4 & A5 & A6 & A7); split; [exact A1|]; split; [exact A2|];
            exists RLO, RHI; repeat (split; [assumption|]);
            change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in *; unfold shw in *;
            eapply wr_at_transport; [exact A7| exact WM]);
      assert (FMTc : SN.astr_ok RNG mc AddrAU.d_dsl____str__1 fmt) by (eapply astr_ok_munch; [exact FMT| exact MUs| exact WM| exact HIn]);
      assert (PFXc : SN.pfx_ok RNG mc)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_s0kit.pfx_ok_munch; [exact PFX| exact MUs| exact WM|];
            cbn [disjoint_from]; split; [| exact I];
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF;
            rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold HIGHMEM_LO in *; lia);
      assert (AAc : SN.aargs_ok RNG mc ([Z_to_bv 64 AddrAU.d_dsl____str__2; Z_to_bv 64 rep; w80; w88; w96] ++ [w104; w120; w128; w144; w160]) args)
        by (eapply aargs_ok_munch; [exact AA| exact MUs| exact WM| exact HIn]);
      assert (ASHc : ashenv mc)
        by (eapply ashenv_transport; [exact ASH| exact MUs| exact WM|];
            unfold ashsafe; cbn [disjoint_from]; repeat split; try exact I; unfold HIGHMEM_LO in *; lia);
      assert (SSPc : ssp_cells mc canary)
        by (destruct SSP as [G1 G2]; change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs with psegs in *;
            split; (eapply rw_cells_transport; [eassumption| exact MUs| exact WM|]);
            cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I;
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.got_ssp,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.ssp_guard; lia)
    end.
    clear MUs HAs HIn SZD SZS AWD AWS FMT PFX AA ASH SSP.
    lazymatch type of FR with rw_cells _ ?mx _ [C8 _; C8 _; C8 _; C8 _; C8 _; CB 8 ?j] =>
      assert (STWc : bytes_at psegs mx (SP + -48) (u64s [w104; w120; w128; w144; w160]))
        by (pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_bytes_at _ _ _ _ FR) as B; cbn [cells_bytes cbytes] in B;
            replace (le8 w104 ++ le8 w120 ++ le8 w128 ++ le8 w144 ++ le8 w160 ++ j ++ [])
              with (u64s [w104; w120; w128; w144; w160] ++ j) in B
              by (cbn [u64s]; rewrite <- !app_assoc, app_nil_r; reflexivity);
            exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) B)))
    end.
    (* the call *)
    call (snprintfA_spec SNPN RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (SP + -48) D 240 AddrAU.d_dsl____str__1 junk fmt
            [w104; w120; w128; w144; w160] args ps (zlength o) lo canary).
    all: try change (zlength [w104; w120; w128; w144; w160]) with 5.
    all: lazymatch goal with
         | |- PL.pass1_ok _ = _ => exact P1
         | |- PL.printf_pieces _ _ = _ => exact PP
         | |- PL.fp_calls _ _ _ = _ => exact FPC
         | |- rw_cells _ _ _ [CB _ _] => exact CJ
         | |- shz _ _ _ _ => exact SZDc
         | |- Callee6a.asan_win _ _ 240 => exact AWDc
         | |- Callee6a.asan_win _ _ _ => exact AWSc
         | |- SN.astr_ok _ _ _ _ => exact FMTc
         | |- SN.pfx_ok _ _ => exact PFXc
         | |- bytes_at _ _ _ _ => exact STWc
         | |- SN.aargs_ok _ _ _ _ => exact AAc
         | |- stk _ _ _ _ => exact ST
         | |- stk_shz0 _ _ _ _ => exact SZSc
         | |- ssp_cells _ _ => exact SSPc
         | |- mem_inv _ _ => eassumption
         | |- ashenv _ => exact ASHc
         | |- frm0 _ => exact FRM
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng _ _ _ =>
             first [exact RD| exact RIMG| (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSTK| lia| lia])]
         | |- CalleeF6a.win_shad_rng _ _ 240 => exact WSD
         | |- CalleeF6a.win_shad_rng _ _ _ => exact WSS
         | |- _ = _ => first [reflexivity | (f_equal; lia)]
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ _ => idtac
         | |- ?G => first [ (unfold SN.SNP6A_STK, SN.VSN6A_STK, KHIGH; lia) | lia | (idtac "UNSOLVED" G; fail 1) ]
         end.
    rename POST into LINE2. rewrite CC in LINE2. replace (240 - 1) with 239 in LINE2 by lia.
    (* add sp,sp,48 ; blez a0 (r >= 1) *)
    zstep.
    match goal with H : stk psegs _ lo (SP + -48) |- _ => rename H into ST2 end.
    release_frame FR ST2 SP.
    zstep. brF_f Br. try clear Br.
    (* mv a2,a0 ; li a0,239 ; bltu a2,a0 ; [li a2,239] : a2 = min(r, 239) *)
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (zlength o) 239) as [LT|GE].
    all: [> brF_t Br; try clear Br; replace (Z_to_bv 64 (zlength o)) with (Z_to_bv 64 (Z.min (zlength o) 239)) by (f_equal; lia)
         | brF_f Br; try clear Br; zstep; replace (Z_to_bv 64 239) with (Z_to_bv 64 (Z.min (zlength o) 239)) by (f_equal; lia) ].
    (* auipc ; ld a0 = the .got slot (&stdout) ; srl ; add s3 ; lbu shadow ; bnez *)
    all: zstep; zstep; zstep; zstep.
    all: lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
           let k := eval vm_compute in (Z.shiftr AddrAU.d_stdout 3) in
           assert (RDS : ov_read_bytes psegs mx (wa (k + SHB)) 1 = Some [Z_to_bv 8 0])
             by (eapply (u8ro_read psegs mx _ [Z_to_bv 8 0] 0); [exact SHO| reflexivity| lia|
                   first [reflexivity| (unfold SHB; reflexivity)| (f_equal; unfold SHB; lia)]]);
           assert (RSHO' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (k + SHB) 1)
             by (unfold SHB; exact RSHO)
         end.
    all: zstep; zstep; brF_f Br; try clear Br.
    (* ld a3,0(a0) = stdout ; li a1,1 ; ld a0,376(s1) = line ; jal fwrite *)
    all: zstep; zstep; zstep; zstep.
    all: eapply K; eassumption.
  Qed.

  (** fwrite's return .. target_run+0x3d40: li a0,-8 ; 30 x sb a0,k(s7) (the line buffer poisoned back) *)
  Lemma A_tr_S0_ps : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (Q : machine_state -> Prop) (SP GP SPE S1 V FB : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    rw_cells psegs m (shadow_of FB + 141) (shl_cells 0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of FB + 141) 55 ->
    mem_inv psegs m ->
    (forall (m' : word -> option byte) (y10 : word),
       rw_cells psegs m' (shadow_of FB + 141) (shl_cells 0xf8) -> munch [(shadow_of FB + 158, shadow_of FB + 188)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
         (MS (lregs0 SP GP SPE S1 V FB x1 x5 x6 x7 y10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
             F (Z_to_bv 64 A_TR_RES) fc None m' (seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (lregs0 SP GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
          F (Z_to_bv 64 A_TR_FWR) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SHL RSH MI K. unfold lregs0 in *.
    pose proof (munch_refl [(shadow_of FB + 158, shadow_of FB + 188)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    unfold A_TR_FWR, A_TR_RES in *. unfold shl_cells in SHL. cbn [map repeat app] in SHL.
    zstep.
    (* the byte stores normalise a literal register only when it is nonnegative *)
    replace (Z_to_bv 64 (-8)) with (Z_to_bv 64 18446744073709551608) by (apply Z_to_bv_eqm; reflexivity).
    (*      one sentence per store (a `do 30 zstep` sentence was 5.35 s u) *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    assert (E8 : Z_to_bv 8 18446744073709551608 = Z_to_bv 8 248) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    rewrite E8 in *.
    eapply K; eassumption.
  Qed.
End TrS0.
