(*                      (claim                    , C5 group A01 row;           's grant       ,     ; api r2         , ASan
   pin         , lps         ): D17b/DUA/Tr2/D6A/AFake_sf5.v = THE r2 PORT of         D17b/D6A/AFake_sf5.v (90 lines, replay
   count 0): the walk of __asan_stack_free_5. r2's function has the 11-15 shape instruction for instruction except the ld
   displacement at __asan_stack_free_5+0x20 (                         , both images, diff = that one line).
             's                the entry literal -> AddrAU.f___asan_stack_free_5 (LIT), the 11-15 image top in the fl premise
   -> AddrAU.img_hi (LAYOUT); F5W (the poison word 0xf5f5f5f5f5f5f5f5, a data value) kept.               7 import lines.
   BY HAND: RELABEL BLIND SPOT (decimal,    ): the f5 constant's 11-15 address in decimal (2 places) -> addr!
   (AddrAU.p___asan_stack_free_5__1c - 636), the auipc / ld pair at __asan_stack_free_5+0x1c / +0x20 (AddrA's p_ value is
   the auipc base; checked against both ELFs by                                 the 11-15 base minus 1240 is the 11-15
   literal, r2's base minus 636 is the ld target); Require AddrA / Import AddrEval. STATEMENT CHANGE (   , to           
   before publish): stack_free5_cspec's premise "<11-15 image top> <= fl" now reads "AddrAU.img_hi <= fl".       the
   32 shadow stores' `do 32 zstep` split into four `do 8 zstep` sentences. *)
(*                AU EDITION (claim               ,                   ): relabel_au of            over the placed DUA text           VALUE CORRECTION,     note: the ld displacement of the auipc / ld pair in __asan_stack_free_5 (offsets 28 / 32) differs between the pins, so the F5W read-only cell is addr! (AddrAU.p___asan_stack_free_5__1c - 1456) on AU, beside the ASan form addr! (AddrA.p___asan_stack_free_5__1c - 636); both pins land on the same symbol-relative word (                      over both ELFs). The two code uses changed; the comment above keeps the DUA history. Statements unchanged. *)
(* reloc14 c9d724abd4692a23d644285a4b85f39a *)
(* mmap-port (A-RT, ASan line,           ): __asan_stack_free_5 in the kit's evt form: a 16-byte frame, the flag
   address read from the frame's word 2040 and the flag cleared, MemToShadow, then 32 words of f5 into the frame's
   shadow from the image's constant at [a1115]. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg RtCells AProto ABase F_m2s_b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit FsKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= solve_load_g.
Local Ltac solve_store ::= solve_store_g.

Section CANSEC1. Context {rc : runConstT}.
Definition ASTKFREE5 : Z := AddrAU.f___asan_stack_free_5.

(* the f5 word the runtime stores into the shadow *)
Definition F5W : Z := 0xf5f5f5f5f5f5f5f5.

Definition sf5_cpost (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
    (lo F fl : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp); (fl, fl + 1); (shad F, shad F + 256)] m m'
    /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (bv_unsigned sp)
    /\ rw_cells asegs m' fl [C1 (Z_to_bv 8 0)]
    /\ rw_cells asegs m' (shad F) (map C8 (repeat (Z_to_bv 64 F5W) 32)).

Lemma stack_free5_cspec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (FR : bvmap 5 word) fc (m : amem) (lo F fl : Z) (fb : byte) (js : list word),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 16 -> ATOP <= lo ->
  rt_got m -> rt_shbase m -> rt_layout m ->
  a0 = Z_to_bv 64 F -> ((F + 1 <= KLOW) \/ (KHIGH <= F /\ F + 1 <= KEND)) -> 0 <= F -> F + 2048 <= ATOP ->
  rw_cells asegs m (F + 2040) [C8 (Z_to_bv 64 fl)] ->
  AddrAU.img_hi <= fl -> fl + 1 <= ATOP ->
  rw_cells asegs m fl [C1 fb] ->
  length js = 32%nat -> rw_cells asegs m (shad F) (map C8 js) ->
  (fl + 1 <= shad F \/ shad F + 256 <= fl) -> shad F + 256 <= ATOP ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (F + 2040) 8 -> rng RNG fl 1 -> rng RNG (shad F) 256 ->
  evtF asegs RNG (sf5_cpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo F fl m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        FR (Z_to_bv 64 ASTKFREE5) fc None m (seg_rom asegs)).
Proof.
  intros until js.
  intros MI ST LO CEIL GOT SHB LAY A0 KR0 F0 FT FW FL0 FL1 FB JL JS FSD FST RIMG RSTK RFW RFL RSH.
  subst a0.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (fl, fl + 1); (shad F, shad F + 256)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof atop_range as ATR.
  destruct js as [|q0 [|q1 [|q2 [|q3 [|q4 [|q5 [|q6 [|q7 [|q8 [|q9 [|q10 [|q11 [|q12 [|q13 [|q14 [|q15
                  [|q16 [|q17 [|q18 [|q19 [|q20 [|q21 [|q22 [|q23 [|q24 [|q25 [|q26 [|q27 [|q28 [|q29 [|q30 [|q31
                  [|q32 js]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]; cbn [length] in JL; try lia. cbn [map] in JS.
  unfold ASTKFREE5 in *.
  (* the f5 word in the image's read-only data *)
  assert (RO : ro_cells asegs m (addr! (AddrAU.p___asan_stack_free_5__1c - 1456)) [C8 (Z_to_bv 64 F5W)]).
  { pose proof (ro_cells_image asegs m (addr! (AddrAU.p___asan_stack_free_5__1c - 1456)) (le8 (Z_to_bv 64 F5W)) MI ltac:(vm_compute; reflexivity) ltac:(lia)
                  ltac:(rewrite length_le8; lia)) as R.
    destruct R as [_ BA]. split; [cbn; tauto|]. cbn [cells_bytes cbytes] in BA |- *. exact BA. }
  carve_frame 16%nat ST.
  zstep. zstep. zstep.
  zstep.
  zstep.
  zstep.
  zstep. call m2sb_spec; first [ eassumption | (rewrite unsigned_lit by lia; exact KR0) | idtac ].
  rewrite unsigned_lit by lia.
  zstep. zstep.
  (* r2,       the 32 shadow stores in four sentences (one `do 32 zstep` took 4.1 s u) *)
  do 8 zstep.
  do 8 zstep.
  do 8 zstep.
  do 8 zstep.
  do 4 zstep.
  lazymatch goal with H : stk asegs _ lo _ |- _ => rename H into ST9 end.
  lazymatch goal with H : rw_cells asegs _ (bv_unsigned sp + -16) _ |- _ => rename H into FRM end.
  release_frame FRM ST9 (bv_unsigned sp).
  lazymatch goal with H : mem_inv asegs _ |- _ => rename H into MI9 end.
  apply evtF_done. unfold sf5_cpost.
  do 16 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI9|]. split; [exact ST9|].
  split; [exact FB| exact JS].
Qed.

End CANSEC1.
