(*                          (                ,    ; walk first):                           = the r2 twin of the 11-15 ASan
   D17b/DUA/Sp/A_tr_S0.v (       , replay-free;           's relabelled base relabel/e5         ; its headers follow), over the r2
   ASan pin          (code by symbol + offset:              asan target_run 0x6150 0x6310 ->              ; PC-relative targets
   by name:                asan target_run 0x6150 0x6310).
   r2 code (target_run+0x6150 .. +0x62e8), the same shape as the 11-15 original:
     ms   +0x6150 li a2,16 ; ld a0,496(s1) [&V.arena = FB + 480 + 176] ; li a1,0 ; jal __asan_memset ;
          +0x6160 30 x sb zero,k(s7), k = 158 .. 187 (in another order)                    (the line's shadow unpoisoned)
     snp  +0x61d8 eight loads from V (s10) +80 .. +160 ; sp -= 48 ; five stack words ; a2 = AddrA.d_dsl____str__1 (the
          format), a3 = AddrA.d_dsl____str__2 ("zlib"), a1 = 240, a0 = ld 400(s1) [the line FB + 1264], a4 = ld 480(s1) [rep] ;
          jal snprintf ; sp += 48 ; blez -> +0x6270 ; a2 = min(r, 239) ; a0 = ld AddrA.a_target_run_10 (stdout's GOT slot) ;
          its shadow byte via s6 (= SHB) ; bnez -> the report ; a3 = ld 0(a0) ; a1 = 1 ; a0 = ld 400(s1) ; jal fwrite
     ps   +0x6270 li a0,-8 ; 30 x sb a0,k(s7)                                                   (poisoned back)
   WHAT DIFFERS FROM THE 11-15 WALK: the frame words 496 / 400 / 480 (11-15: 472 / 392 / 456); r2 lregs0 (A_tr_J) takes the fake
   frame base FB (s7 = shadow_of FB, s8 = FB + 160, s6 = SHB, s10 = V, s11 = V + 192); the ms / ps lemmas keep the 11-15
   shadow parameter SHF with the premise SHF = shadow_of FB; the image's string, slot and shadow numerals of the 11-15 text are
   AddrA names (or computed by vm_compute at proof time: no address in the text). *)
(* s5,           , WITH ArmStmtA r4 (the conjunct `ac_sp F - 32 <= al_top`;             's ruling (A) on my note
   -2336): THE REAL FRAME's FOOTPRINT HERE IS 672 BYTES (`rng RNG S1 672`) WHERE THE EDITION BEFORE HAD 704: the frame's
   last 32 bytes can lie above al_top, and fpA's first clause gives no more. *)
(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER TEXT r0:       's DUA/Sp/A_tr_S0
   (the summary's raw walk, footprint form) PORTED TO THE ORIGINAL's CODE. Raw walks: they do not depend on the fragments'
   statements. The summary S0, cut at the two calls into the program's stdio: ms (V.arena = V.live = 0, the line buffer
   unpoisoned), snp (the eight counters, the five stack words, snprintf(line, 240, .str.1, "zlib", rep, ...), n := min(r, 239),
   stdout through its GOT slot, fwrite(line, 1, n, stdout)), ps (the line buffer poisoned back). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_tr_J A_tr_RE ASpCallee.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpKit ASpKitB A_hclearA ASpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import StdioFiles Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeSnp6a CalleeFw6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_snpkit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition A_TR_SUM1 : Z := AddrA.f_target_run + 0x6150.
Definition A_TR_SARG : Z := AddrA.f_target_run + 0x61d8.   (** after the 30 unpoison stores target_run+0x6160 .. +0x61d4 *)
Definition A_TR_SNR : Z := AddrA.f_target_run + 0x6230.    (** snprintf's return (jal at target_run+0x622c) *)
Definition A_TR_FWR : Z := AddrA.f_target_run + 0x6270.    (** fwrite's return (jal at target_run+0x626c) *)
(* the end of the repeat (frag RE), target_run+0x62ec, is A_tr_RE.A_TR_RE0 *)

(** the fake frame's shadow from + 141: the middle redzone f2 x17 (V ends at FB + 1128), the line (30 bytes, [v]; the line
    is FB + 1264 .. + 1504), the right redzone f3 x8 *)
Definition shl_cells (v : Z) : list cell := map (fun x => C1 (Z_to_bv 8 x)) (repeat 0xf2 17 ++ repeat v 30 ++ repeat 0xf3 8).

(** what the memset part writes: V.arena / V.live, memset's stack window and its shadow, the line's 30 shadow bytes *)
Definition s0ms_ws (V SP SHF : Z) : list (Z * Z) :=
  [(V + 176, V + 192); (SP - 4096, SP);
   (shadow_of (SP - 4096), shadow_of (SP - 4096) + Z.of_nat (nshz (SP - 4096) 4096)); (SHF + 158, SHF + 188)].

Section TrS0.
  Context {rc : runConstT}.
  Hypothesis MSETR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeR6a.asan_memset_run6aR.

  Lemma A_tr_S0_ms : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB SHF : Z) (junk : list byte)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word),
    SHF = shadow_of FB ->
    S1 + 704 <= 2^47 -> rng RNG S1 672 ->
    rw_cells psegs m (S1 + 496) [C8 (Z_to_bv 64 (V + 176))] ->
    AddrA.img_hi <= V -> V + 648 <= 2^47 ->
    rw_cells psegs m (V + 176) [CB 16 junk] -> shz psegs m (V + 176) 16 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m (V + 176) 16 ->
    AddrA.img_hi <= SHF -> SHF + 196 <= 2^47 -> rng RNG (SHF + 141) 55 ->
    rw_cells psegs m (SHF + 141) (shl_cells 0xf8) ->
    (SHF + 196 <= shadow_of (S1 - 4096) \/ shadow_of (S1 - 4096) + Z.of_nat (nshz (S1 - 4096) 4096) <= SHF + 141) ->
    (SHF + 196 <= S1 - 4096 \/ S1 <= SHF + 141) -> (SHF + 196 <= V + 176 \/ V + 192 <= SHF + 141) ->
    (V + 192 <= S1 - 4096 \/ S1 <= V + 176) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m -> mem_inv psegs m ->
    HIGHMEM_LO <= S1 - 4096 -> stk_shz0 psegs m S1 4096 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (S1 - 4096) 4096 ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (S1 - 4096) 4096 -> rng RNG (V + 176) 16 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG (V + 176) 16 ->
    (forall (m' : word -> option byte) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       rw_cells psegs m' (V + 176) [CB 16 (repeat (Z_to_bv 8 0) 16)] -> rw_cells psegs m' (SHF + 141) (shl_cells 0) ->
       munch (s0ms_ws V S1 SHF) m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk_shz0 psegs m' S1 4096 ->
       evtF psegs RNG Q
         (MS (lregs0 GP SPE S1 V FB y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 y28 y29 y30 y31)
             F (Z_to_bv 64 A_TR_SARG) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                                 x28 x29 x30 x31)
                         F (Z_to_bv 64 A_TR_SUM1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ESH S1B RS SVA VI VB CJ SZJ AWJ SHI SHB' RSH SHL D1 D2 D3 D4 RT MI HSP SZS MAPS RIMG RSTK RV WSR K.
    unfold lregs0 in *. rewrite <- ESH in *. pose proof (@ATOP_lo rc) as AL. unfold HIGHMEM_LO in HSP.
    pose proof (munch_refl (s0ms_ws V S1 SHF) m) as MU. pose proof (wmono_refl psegs m) as WM.
    unfold A_TR_SUM1, A_TR_SARG, s0ms_ws in *. unfold shl_cells in SHL. cbn [map repeat app] in SHL.
    (* li a2,16 ; ld a0,496(s1) ; li a1,0 ; jal __asan_memset *)
    zstep. zstep. zstep. zstep.
    call (memsetA_spec MSETR RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ S1 (V + 176) 0 16 junk).
    all: lazymatch goal with
         | |- _ = _ => reflexivity
         | |- 0 < _ -> shz _ _ _ _ /\ _ => intros _; split; [exact SZJ| exact AWJ]
         | |- 0 < _ -> _ => intros _; exact WSR
         | |- rw_cells _ _ _ _ => exact CJ
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA _ => exact RT
         | |- mem_inv _ _ => eassumption
         | |- stk_shz0 _ _ _ _ => exact SZS
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped _ _ _ => exact MAPS
         | |- rng _ _ _ => first [exact RIMG| exact RSTK| exact RV]
         | |- evtF _ _ _ _ => idtac
         | |- ?G => first [ (unfold HIGHMEM_LO; lia) | lia | (idtac "UNSOLVED" G; fail 1) ]
         end.
    clear SZS.
    (* 30 x sb zero,k(s7) over the line's shadow (r2: k = 162 .. 165, 158 .. 161, 170 .. 173, ...: the same 30 bytes) *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) => pose proof (munch_refl [(SHF + 158, SHF + 188)] m1) as MUs end.
    (*       five sentences of six stores (one `do 30 zstep` sentence took 4.9 s u, a4) *)
    do 6 zstep. do 6 zstep. do 6 zstep. do 6 zstep. do 6 zstep.
    lazymatch goal with H : stk_shz0 psegs _ S1 4096 |- _ =>
      assert (SZE := ASpPres.shz0_munchA _ _ _ _ _ H MUs ltac:(cbn [disjoint_from]; lia)) end.
    eapply K; eassumption.
  Qed.

  Hypothesis SNPN : SN.snprintf_run6a.

  (** target_run+0x61d8 .. fwrite's entry: the eight counters, the five stack words, snprintf(line, 240, the format, "zlib",
      rep, ...), r > 0, n := min(r, 239), stdout through its GOT slot (shadow-checked), fwrite(line, 1, n, stdout) *)
  Lemma A_tr_S0_snp : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB lo D rep : Z)
      (w80 w88 w96 w104 w120 w128 w144 w160 : word) (junk : list byte) (fmt o : list Z) (args : list PL.parg)
      (ps : list (list Z)) (canary : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word),
    (* the stack (sp = s1; the frame's 704 bytes lie above it) *)
    KHIGH <= lo -> lo <= S1 - 48 - SN.SNP6A_STK -> S1 + 704 <= 2^47 ->
    stk psegs m lo S1 -> stk_shz0 psegs m (S1 - 48) SN.SNP6A_STK ->
    Callee6a.asan_win m (S1 - 48 - SN.SNP6A_STK) SN.SNP6A_STK ->
    (* the slots and the counters *)
    rw_cells psegs m (S1 + 400) [C8 (Z_to_bv 64 D)] ->
    rw_cells psegs m (S1 + 480) [C8 (Z_to_bv 64 rep)] ->
    rw_cells psegs m (V + 80) [C8 w80] -> rw_cells psegs m (V + 88) [C8 w88] -> rw_cells psegs m (V + 96) [C8 w96] ->
    rw_cells psegs m (V + 104) [C8 w104] -> rw_cells psegs m (V + 120) [C8 w120] -> rw_cells psegs m (V + 128) [C8 w128] ->
    rw_cells psegs m (V + 144) [C8 w144] -> rw_cells psegs m (V + 160) [C8 w160] ->
    (* the line *)
    AddrA.img_hi <= D -> rw_cells psegs m D [CB 240 junk] -> shz psegs m D 240 -> Callee6a.asan_win m D 240 ->
    (D + 240 <= lo \/ S1 <= D) -> (D + 240 <= S1 \/ S1 + 704 <= D) ->
    (* the format and the arguments *)
    SN.astr_ok RNG m AddrA.d_dsl____str__1 fmt -> PL.pass1_ok (fmt ++ [0]) = true -> SN.pfx_ok RNG m ->
    PL.printf_pieces (fmt ++ [0]) args = Some (ps, zlength o) -> concat ps = o -> 1 <= zlength o < 2^31 ->
    PL.fp_calls (length (fmt ++ [0])) (fmt ++ [0]) args = [] ->
    SN.aargs_ok RNG m ([Z_to_bv 64 AddrA.d_dsl____str__2; Z_to_bv 64 rep; w80; w88; w96] ++ [w104; w120; w128; w144; w160]) args ->
    (* stdout's pointer: the GOT slot, the stdout const, its shadow byte *)
    rw_cells psegs m AddrA.a_target_run_10 [C8 (Z_to_bv 64 AddrA.d_stdout)] ->
    rw_cells psegs m AddrA.d_stdout [C8 (Z_to_bv 64 RSTDOUT)] ->
    u8ro psegs m (shadow_of AddrA.d_stdout) [Z_to_bv 8 0] ->
    (* the runtime *)
    ssp_cells m canary -> mem_inv psegs m -> ashenv m -> frm0 fc ->
    (* the footprint *)
    rng RNG lo (S1 - lo) -> rng RNG S1 672 -> rng RNG (V + 80) 88 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG D 240 ->
    CalleeF6a.win_shad_rng RNG D 240 -> CalleeF6a.win_shad_rng RNG (S1 - 48 - SN.SNP6A_STK) SN.SNP6A_STK ->
    rng RNG (shadow_of AddrA.d_stdout) 1 ->
    (forall (m' : word -> option byte) (Ft : bvmap 5 word) (fc' : bv 32) (junk' : list byte)
            (y5 y6 y7 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       rw_cells psegs m' D [CB (Z.to_nat (Z.min (zlength o) 239)) (zb (firstn (Z.to_nat (Z.min (zlength o) 239)) o));
                            CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (239 - Z.min (zlength o) 239)) junk'] ->
       munch [(lo, S1); (D, D + 240)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo S1 ->
       ssp_cells m' canary -> frm0 fc' ->
       evtF psegs RNG Q
         (MS (lregs0 GP SPE S1 V FB (Z_to_bv 64 A_TR_FWR) y5 y6 y7 (Z_to_bv 64 D) (Z_to_bv 64 1)
                     (Z_to_bv 64 (Z.min (zlength o) 239)) (Z_to_bv 64 RSTDOUT) y14 y15 y16 y17 x18 x19 x20 y28 y29 y30 y31)
             Ft (Z_to_bv 64 CalleeFw6a.A6A_FWRITE_TR) fc' None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                                 x28 x29 x30 x31)
                         F (Z_to_bv 64 A_TR_SARG) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros KLO LOS S1B ST SZS AWS C264 C320 V80 V88 V96 V104 V120 V128 V144 V160
      DI CJ SZD AWD DLO DS1 FMT P1 PFX PP CC LO FPC AA GOT SOC SHO SSP MI ASH FRM RSTK RS RV RIMG RD WSD WSS RSHO K.
    unfold lregs0 in *. pose proof (@ATOP_lo rc) as AL. unfold KHIGH in KLO.
    assert (SPB : S1 < 2^47) by lia.
    assert (LOS' : lo + 16528 <= S1) by (unfold SN.SNP6A_STK, SN.VSN6A_STK in LOS; lia).
    (* stdout's shadow byte, as a number computed here (11-15 wrote it as a numeral) *)
    let v := eval vm_compute in (shadow_of AddrA.d_stdout) in
      assert (SHS : shadow_of AddrA.d_stdout = v) by reflexivity.
    rewrite SHS in SHO, RSHO.
    assert (DSH : D + 240 <= shadow_of AddrA.d_stdout \/ shadow_of AddrA.d_stdout + 1 <= D).
    { destruct AWD as (AMR & _). pose proof (shadow_apart_or (AddrA.d_stdout) 8 D 248 AddrA.d_stdout) as H.
      rewrite SHS in H |- *. unfold amem_rng, SHB in *. lia. }
    rewrite SHS in DSH.
    pose proof (munch_refl [(lo, S1); (D, D + 240)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (munch_refl [(S1 - 48, S1)] m) as MUs.
    unfold A_TR_SARG, A_TR_FWR in *.
    (* eight loads from V (s10) *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* add sp,-48 ; sd a1,32(sp) ; auipc ; auipc ; li a1,240 ; add a2 ; add a3 ; 4 x sd ; ld a0 = line ; ld a4 = rep ; jal *)
    zstep. carve_frame 48%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* snprintf's premises at the memory after the five stack stores *)
    assert (DB : 0 <= D /\ D + 248 <= 2^47) by (destruct AWD as (AMR & _); unfold amem_rng, SHB, HIGHMEM_LO in AMR; lia).
    assert (HAs : ASpKit.win_amem [(S1 - 48, S1)]) by (repeat constructor; cbn; unfold amem_rng, SHB, HIGHMEM_LO; lia).
    assert (HIn : ASpKit.win_in HIGHMEM_LO (2^47) [(S1 - 48, S1)]) by (repeat constructor; cbn; unfold HIGHMEM_LO; lia).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (SZDc : shz psegs mc D 240) by (eapply ASpKitB.shz_munch_band; [exact SZD| exact MUs| exact HAs| lia| lia| lia]);
      assert (SZSc : stk_shz0 psegs mc (S1 - 48) SN.SNP6A_STK)
        by (unfold stk_shz0 in *; eapply ASpKit.shz0_munch_band; [exact SZS| exact MUs| exact HAs| ..];
            unfold SN.SNP6A_STK, SN.VSN6A_STK; lia);
      assert (AWDc : Callee6a.asan_win mc D 240)
        by (destruct AWD as (A1 & A2 & RLO & RHI & A3 & A4 & A5 & A6 & A7); split; [exact A1|]; split; [exact A2|];
            exists RLO, RHI; repeat (split; [assumption|]);
            change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in *; unfold shw in *;
            eapply wr_at_transport; [exact A7| exact WM]);
      assert (AWSc : Callee6a.asan_win mc (S1 - 48 - SN.SNP6A_STK) SN.SNP6A_STK)
        by (destruct AWS as (A1 & A2 & RLO & RHI & A3 & A4 & A5 & A6 & A7); split; [exact A1|]; split; [exact A2|];
            exists RLO, RHI; repeat (split; [assumption|]);
            change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in *; unfold shw in *;
            eapply wr_at_transport; [exact A7| exact WM]);
      assert (FMTc : SN.astr_ok RNG mc AddrA.d_dsl____str__1 fmt) by (eapply astr_ok_munch; [exact FMT| exact MUs| exact WM| exact HIn]);
      assert (PFXc : SN.pfx_ok RNG mc)
        by (destruct PFX as (U & AW & WS); unfold SN.pfx_ok, SN.A6A_PFX in *; split; [| split; [| exact WS]];
            [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.unpoisoned_munch; [exact U| exact MUs|];
             (* the printf prefix's shadow bytes, computed here (11-15 wrote them as numerals) *)
             let a := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad AddrA.a_printf_core_3) in
             let b := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad (AddrA.a_printf_core_3 + 9 - 1)) in
             replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad AddrA.a_printf_core_3) with a by reflexivity;
             replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad (AddrA.a_printf_core_3 + 9 - 1)) with b by reflexivity;
             cbn [disjoint_from]; split; [lia| exact I]
            | destruct AW as (A1 & A2 & RLO & RHI & A3 & A4 & A5 & A6 & A7); split; [exact A1|]; split; [exact A2|];
              exists RLO, RHI; repeat (split; [assumption|]);
              change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in *; unfold shw in *;
              eapply wr_at_transport; [exact A7| exact WM]]);
      assert (AAc : SN.aargs_ok RNG mc ([Z_to_bv 64 AddrA.d_dsl____str__2; Z_to_bv 64 rep; w80; w88; w96] ++ [w104; w120; w128; w144; w160]) args)
        by (eapply aargs_ok_munch; [exact AA| exact MUs| exact WM| exact HIn]);
      assert (ASHc : ashenv mc)
        by (eapply ashenv_transport; [exact ASH| exact MUs| exact WM|];
            unfold ashsafe; cbn [disjoint_from]; repeat split; try exact I; unfold HIGHMEM_LO in *; lia);
      assert (SSPc : ssp_cells mc canary)
        by (destruct SSP as [G1 G2]; change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with psegs in *;
            split; (eapply rw_cells_transport; [eassumption| exact MUs| exact WM|]);
            cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I;
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.got_ssp,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.ssp_guard; lia)
    end.
    clear MUs HAs HIn SZD SZS AWD AWS FMT PFX AA ASH SSP.
    lazymatch type of FR with rw_cells _ ?mx _ [C8 _; C8 _; C8 _; C8 _; C8 _; CB 8 ?j] =>
      assert (STWc : bytes_at psegs mx (S1 + -48) (u64s [w104; w120; w128; w144; w160]))
        by (pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.SysStep.rw_cells_bytes_at _ _ _ _ FR) as B; cbn [cells_bytes cbytes] in B;
            replace (le8 w104 ++ le8 w120 ++ le8 w128 ++ le8 w144 ++ le8 w160 ++ j ++ [])
              with (u64s [w104; w120; w128; w144; w160] ++ j) in B
              by (cbn [u64s]; rewrite <- !app_assoc, app_nil_r; reflexivity);
            exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) B)))
    end.
    (* the call *)
    call (snprintfA_spec SNPN RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (S1 + -48) D 240
            AddrA.d_dsl____str__1 junk fmt [w104; w120; w128; w144; w160] args ps (zlength o) lo canary).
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
         | |- rng _ _ _ => first [exact RD| exact RIMG| (eapply rng_sub; [exact RSTK| lia| lia])]
         | |- CalleeF6a.win_shad_rng _ _ 240 => exact WSD
         | |- CalleeF6a.win_shad_rng _ _ _ => exact WSS
         | |- _ = _ => first [reflexivity | (f_equal; lia)]
         | |- evtF _ _ _ _ => idtac
         | |- ?G => first [ (unfold SN.SNP6A_STK, SN.VSN6A_STK, KHIGH; lia) | lia | (idtac "UNSOLVED" G; fail 1) ]
         end.
    rename POST into LINE2. rewrite CC in LINE2. replace (240 - 1) with 239 in LINE2 by lia.
    (* add sp,48 ; blez a0 (r >= 1) *)
    zstep.
    match goal with H : stk psegs _ lo (S1 + -48) |- _ => rename H into ST2 end.
    release_frame FR ST2 S1.
    zstep. brF_f Br. try clear Br.
    (* mv a2,a0 ; li a0,239 ; bltu a2,a0 ; [li a2,239] : a2 = min(r, 239) *)
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (zlength o) 239) as [LT|GE].
    all: [> brF_t Br; try clear Br; replace (Z_to_bv 64 (zlength o)) with (Z_to_bv 64 (Z.min (zlength o) 239)) by (f_equal; lia)
         | brF_f Br; try clear Br; zstep; replace (Z_to_bv 64 239) with (Z_to_bv 64 (Z.min (zlength o) 239)) by (f_equal; lia) ].
    (* auipc ; ld a0 = the GOT slot (&stdout) ; srl ; add s6 ; lbu shadow ; bnez *)
    all: zstep; zstep; zstep; zstep.
    all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
           let q := eval vm_compute in (Z.shiftr AddrA.d_stdout 3) in
           assert (RDS : ov_read_bytes psegs mx (wa (q + SHB)) 1 = Some [Z_to_bv 8 0])
             by (eapply (u8ro_read psegs mx (shadow_of AddrA.d_stdout) [Z_to_bv 8 0] 0);
                 [rewrite SHS; eassumption| reflexivity| lia| unfold SHB; vm_compute; reflexivity])
         end.
    all: let q := eval vm_compute in (Z.shiftr AddrA.d_stdout 3) in
         assert (RSHO' : rng RNG (q + SHB) 1) by (unfold SHB; exact RSHO).   (* by conversion; vm_compute on rng hung (a3) *)
    all: zstep; zstep; brF_f Br; try clear Br.
    (* ld a3,0(a0) = stdout ; li a1,1 ; ld a0,400(s1) = line ; jal fwrite *)
    all: zstep; zstep; zstep; zstep.
    all: eapply K; eassumption.
  Qed.

  (** fwrite's return target_run+0x6270 .. +0x62ec: li a0,-8 ; 30 x sb a0,k(s7) (the line buffer poisoned back) *)
  Lemma A_tr_S0_ps : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB SHF : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word),
    SHF = shadow_of FB ->
    rw_cells psegs m (SHF + 141) (shl_cells 0) -> rng RNG (SHF + 141) 55 -> mem_inv psegs m ->
    (forall (m' : word -> option byte) (y10 : word),
       rw_cells psegs m' (SHF + 141) (shl_cells 0xf8) -> munch [(SHF + 158, SHF + 188)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' ->
       evtF psegs RNG Q
         (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 y10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
             F (Z_to_bv 64 A_TR_RE0) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                                 x28 x29 x30 x31)
                         F (Z_to_bv 64 A_TR_FWR) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ESH SHL RSH MI K. unfold lregs0 in *. rewrite <- ESH in *.
    pose proof (munch_refl [(SHF + 158, SHF + 188)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    unfold A_TR_FWR, A_TR_RE0 in *. unfold shl_cells in SHL. cbn [map repeat app] in SHL.
    zstep.
    (* the byte stores normalise a literal register only when it is nonnegative *)
    replace (Z_to_bv 64 (-8)) with (Z_to_bv 64 18446744073709551608) by (apply Z_to_bv_eqm; reflexivity).
    (*       five sentences of six stores (one `do 30 zstep` sentence took 4.0 s u, a4) *)
    do 6 zstep. do 6 zstep. do 6 zstep. do 6 zstep. do 6 zstep.
    assert (E8 : Z_to_bv 8 18446744073709551608 = Z_to_bv 8 248) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    rewrite E8 in *.
    eapply K; eassumption.
  Qed.
End TrS0.
