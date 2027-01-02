(*             (            ,    ): the 11-15 image bound literal of `rng RNG` is written in the approved span form
   `rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)` (as r2 BtFrameFk6a / DeflKitF6a dkf_open) *)
(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* unit-d            (ASan longest_match,           item 3): the contract of longest_match on the dsl ASan image
   (deflate_slow and deflate_fast call it), D6U/Lmatch6u_run.longest_match_correct's text over D6A/DS6a plus what the
   ASan code adds, in the footprint form (                 /       ): the run is mstepsF over the caller's footprint
   RNG, with one rng fact per object the run touches. On ASan it is a leaf (AddrA.f_longest_match, 2012 bytes) with a
   144-byte frame (ra, s0 - s11 and five spill slots, none instrumented); every load of the state, the window and
   prev, and the store of match_start, is behind a shadow check whose byte is 0 over shz0, so no __asan_report_* call
   is reached. Statement only: the proof is D6A/Lmatch6a_run. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz LmatchModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import RtCellsA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition A6A_LONGEST_MATCH : Z := AddrA.f_longest_match.
Definition LM_FRAME6a : Z := 144.
(* the temporaries and arguments; ra, sp, s0 - s11 are restored *)
Definition LM_CLOB6a : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

(* U's premises (with the 144-byte frame), then the ASan ones (the shadow-base cells, the zero shadow and the
   LowMem / HighMem placement of the state, the window, prev and the frame), then the footprint: the image (the
   shadow-base .got cell and variable), the frame, and each of the state, the window and prev with its shadow *)
Definition longest_match_run6aF : Prop :=
  forall (RNG : footprint) (mem : word -> option byte) (S sp : Z) (p : ds_ptrs) (ds : deflate_state) (ra : word)
         (regs : bvmap 5 word) (cur : Z),
    ret_ok ra ->
    ds6a_scalars mem S p ds -> ds6a_windowA mem p ds -> ds6a_prevA mem p ds ->
    (forall i, 0 <= i < arr_len (ds_window ds) -> 0 <= arr_get (ds_window ds) i < 256) ->
    (forall i, 0 <= i < arr_len (ds_prev ds) -> 0 <= arr_get (ds_prev ds) i < 65536) ->
    0 <= S /\ S + ds6a_SIZE <= 2 ^ 63 ->
    0 < p_window p /\ p_window p + arr_len (ds_window ds) <= 2 ^ 63 ->
    0 < p_prev p /\ p_prev p + 2 * arr_len (ds_prev ds) <= 2 ^ 63 ->
    S mod 8 = 0 -> p_prev p mod 2 = 0 ->
    (sp <= S \/ S + ds6a_SIZE <= sp - LM_FRAME6a) ->
    (sp <= p_window p \/ p_window p + arr_len (ds_window ds) <= sp - LM_FRAME6a) ->
    (sp <= p_prev p \/ p_prev p + 2 * arr_len (ds_prev ds) <= sp - LM_FRAME6a) ->
    (S + ds6a_SIZE <= p_window p \/ p_window p + arr_len (ds_window ds) <= S) ->
    (S + ds6a_SIZE <= p_prev p \/ p_prev p + 2 * arr_len (ds_prev ds) <= S) ->
    mapped mem (sp - LM_FRAME6a) LM_FRAME6a -> mapped mem S ds6a_SIZE ->
    0 <= ds_strstart ds /\ ds_strstart ds + 258 < arr_len (ds_window ds) /\ arr_len (ds_window ds) <= 2 ^ 31 ->
    0 <= ds_w_mask ds < arr_len (ds_prev ds) /\ arr_len (ds_prev ds) <= 2 ^ 31 ->
    0 <= ds_prev_length ds <= 258 -> 0 <= ds_nice_match ds <= 258 -> 0 <= ds_lookahead ds < 2 ^ 31 ->
    0 <= ds_good_match ds < 2 ^ 31 -> 0 <= ds_max_chain_length ds < 2 ^ 31 -> 262 <= ds_w_size ds < 2 ^ 31 ->
    rt_cellsA mem ->
    shz0 s6a_segs mem S ds6a_SIZE -> shz0 s6a_segs mem (p_window p) (arr_len (ds_window ds)) ->
    shz0 s6a_segs mem (p_prev p) (2 * arr_len (ds_prev ds)) ->
    amem_rng S ds6a_SIZE -> amem_rng (p_window p) (arr_len (ds_window ds)) ->
    amem_rng (p_prev p) (2 * arr_len (ds_prev ds)) ->
    HIGHMEM_LO <= sp - LM_FRAME6a -> sp <= 2 ^ 47 ->
    getr regs 1 = ra -> getr regs 2 = zw sp -> getr regs 10 = zw S -> getr regs 11 = zw cur ->
    1 <= cur < 2 ^ 31 -> Forall (fun c => 0 <= c < ds_strstart ds) (lm_visited ds cur) ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    rng RNG (sp - LM_FRAME6a) LM_FRAME6a ->
    rng RNG S ds6a_SIZE -> rng RNG (shadow_of S) (Z.of_nat (nshz S ds6a_SIZE)) ->
    rng RNG (p_window p) (arr_len (ds_window ds)) ->
    rng RNG (shadow_of (p_window p)) (Z.of_nat (nshz (p_window p) (arr_len (ds_window ds)))) ->
    rng RNG (p_prev p) (2 * arr_len (ds_prev ds)) ->
    rng RNG (shadow_of (p_prev p)) (Z.of_nat (nshz (p_prev p) (2 * arr_len (ds_prev ds)))) ->
    exists R m',
      mstepsF s6a_segs RNG (mkst regs (zw A6A_LONGEST_MATCH) mem s6a_rom) (mkst R ra m' s6a_rom)
      /\ getr R 10 = zw (snd (longest_match ds cur))
      /\ (forall r : reg, reg_in r LM_CLOB6a = false -> getr R r = getr regs r)
      /\ ds6a_scalars m' S p (fst (longest_match ds cur))
      /\ agree_out [(sp - LM_FRAME6a, LM_FRAME6a); (S + 176, 4)] mem m'
      /\ (forall x, mem x <> None -> m' x <> None).

End FXG.
