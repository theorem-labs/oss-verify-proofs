(*         (ZIB_P,           ): the P twin of        's               on the plain dsl build (g-residue's J6BP
   framework, IbCtx6p): the statements of LEN's distance half. dist_arm walks from LEN's length path after the op tests
   (f_inflateBack + 0xae8, `and a0,a1,64`: s8 = 24 again, op in a1, val in s0, the length stored) through the length's
   extra bits, the distance decode (two levels), its extra bits and the too-far check; dcopy_arm walks MATCH's copy
   loop (ROOM with out(), the byte copy) from its head (f_inflateBack + 0xe24) to the dispatch; dist_k_arm is the two
   together, for one back_step at LEN on a length code. Code points:                             NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** ** Code points (                          ,                           ) *)
(* LEN's length path after op == 0 and op & 32 (and `li s8,24`): op & 64, else the length code *)
Definition dist_E : Z := (addr! (AddrP.f_inflateBack + 0xa8c)).
(* MATCH's copy loop head: s8 = wsize; left == 0 -> ROOM *)
Definition dist_M : Z := (addr! (AddrP.f_inflateBack + 0xdb0)).

(** ** The model: LEN on a length code (len_k's last branch) *)
Definition dcopy_k : @BM ZArmsGen.ib_inst ZArmsGen.ib_outst unit :=
  let trip := bseq (ROOM ZArmsGen.ib_out) (bmod match_copy_trip) in
  bseq trip (bwhile 259 (fun w => negb (is_length (w_s w) =? 0)) trip).
Definition dist_k (op : Z) : @BM ZArmsGen.ib_inst ZArmsGen.ib_outst unit :=
  bbind (lift ZArmsGen.ib_in (back_dist_am op)) (fun ok => if ok then dcopy_k else bret tt).

Section Stmt.
  Variable v : ibcv.
  Local Notation S := (bc_S v).

  (* MATCH's loop keeps every IBFIX register but s8 (wsize / left inside a trip): IbCtx6p's IBFIXL (r2) *)

  (** what the distance half needs beyond IBMEM / IBFIX / IBVARS, at dist_E and kept to dist_M: ls_sym's exit
      facts (input bytes, hold, bits), the window's (as len_fast_arm's lf_facts), in() has nothing left (       's
      invariant,       ), out()'s counters (as STORED's ROOM) *)
  Record dist_facts (b : ibst) : Prop := DF {
    df_in_b : forall j, 0 <= j < ir_have (w_r (b_w b)) ->
              0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256;
    df_hold : 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b));
    df_bits : 0 <= ir_bits (w_r (b_w b)) < 64;
    df_win_len : arr_len (is_window (w_s (b_w b))) = bc_WN v;
    df_win_b : forall i, 0 <= i < bc_WN v -> 0 <= arr_get (is_window (w_s (b_w b))) i < 256;
    df_put : 0 <= ir_put (w_r (b_w b));
    df_left : 0 <= ir_left (w_r (b_w b));
    df_put_left : ir_put (w_r (b_w b)) + ir_left (w_r (b_w b)) = is_wsize (w_s (b_w b));
    df_wsize : 0 < is_wsize (w_s (b_w b)) <= 32768 /\ is_wsize (w_s (b_w b)) <= bc_WN v;
    df_whave : 0 <= is_whave (w_s (b_w b)) <= is_wsize (w_s (b_w b));
    df_in_nil : snd (ZArmsGen.ib_in (b_i b)) = [];
    df_in_len : zlength (snd (b_i b)) < 2 ^ 31;
    df_out : 0 <= ZArmsGen.ibo_total (b_o b) <= DslZlib.IB_OUT_MAX /\ 0 <= ZArmsGen.ibo_calls (b_o b) < 2 ^ 62
             /\ 0 <= ZArmsGen.ibo_h (b_o b) < 2 ^ 64;
    df_calls : ZArmsGen.ibo_calls (b_o b) <= ZArmsGen.ibo_total (b_o b) }.

  (** MATCH's head (dist_M): the match back_dist_am accepted, length and offset in the state's cells *)
  Record dc_pre (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop := DCP {
    dc_mem : IBMEM v b I0 M;
    dc_fix : IBFIXL v R;
    dc_vars : IBVARS v (b_w b) R;
    dc_mode : is_mode (w_s (b_w b)) = LEN;
    dc_lenc : cell DPImg.psegs M (S + 108) 4 (is_length (w_s (b_w b)));
    dc_offc : cell DPImg.psegs M (S + 112) 4 (is_offset (w_s (b_w b)));
    dc_len : 3 <= is_length (w_s (b_w b)) <= 258;
    dc_off : 1 <= is_offset (w_s (b_w b));
    dc_far : is_offset (w_s (b_w b))
             <= is_wsize (w_s (b_w b))
                - (if is_whave (w_s (b_w b)) <? is_wsize (w_s (b_w b)) then ir_left (w_r (b_w b)) else 0);
    dc_facts : dist_facts b }.

  (** the premises at dist_E: the symbol's exit on a length code (op in a1, val in s0), the distance table *)
  (* zlib 1.4 (                 , STATEMENT EDIT): the 1.3.1 part `s9 = in()'s descriptor` is gone: 1.4 keeps the
     descriptor in the frame cell FR + 120 (IBMEM's ibframe) and loads it at each in() call (inflateBack + 0x97c,
     + 0xa48, + 0xad8, + 0xc00). (The carried text had `getr R 27 = zw (bc_CP v)`, which is false at 1.4: s11 is
     strm.) *)
  Definition dist_entry (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here dext : Z) : Prop :=
    IBMEM v b I0 M /\ IBFIX v R /\ IBVARS v (b_w b) R /\ is_mode (w_s (b_w b)) = LEN
    /\ getr R 8 = zw (code_val here) /\ getr R 11 = zw (code_op here)
    /\ term_ok LENS 15 here = true /\ is_linkop (code_op here) = false
    /\ code_op here <> 0 /\ Z.land (code_op here) 32 = 0 /\ Z.land (code_op here) 64 = 0
    /\ is_length (w_s (b_w b)) = code_val here /\ cell DPImg.psegs M (bc_S v + 108) 4 (code_val here)
    /\ tab_ok DISTS (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))) (is_distbits (w_s (b_w b))) dext = true
    /\ dext <= cext (is_distcode (w_s (b_w b)))
    /\ match is_distcode (w_s (b_w b)) with CDyn ofs => 0 <= ofs <= 1444 | _ => True end
    /\ dist_facts b.

  (** IbA_Dist: dist_E to MATCH's head when the distance is accepted; to the dispatch at BAD (invalid distance
      code, too far back); to inf_leave when in() refuses *)
  Definition dist_arm_stmt : Prop :=
    forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here dext : Z),
    dist_entry b I0 R M here dext ->
    exists R' M' pc', msteps DPImg.psegs (mkst R (zw dist_E) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ match lift ZArmsGen.ib_in (back_dist_am (code_op here)) b with
         | BOk _ true b' => pc' = dist_M /\ ib_mframe v M M' /\ exists I0', dc_pre b' I0' R' M'
         | BOk _ false b' => ib_arm_post v (BOk unit tt b') M R' M' pc'
         | BOut _ b' => ib_arm_post v (BOut unit b') M R' M' pc'
         end.

  (** IbA_DistCopy: MATCH's copy loop, from its head to the dispatch (length 0, mode LEN) or to inf_leave (out()
      answered non-zero in a ROOM) *)
  Definition dcopy_arm_stmt : Prop :=
    forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    dc_pre b I0 R M ->
    exists R' M' pc', msteps DPImg.psegs (mkst R (zw dist_M) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ ib_arm_post v (dcopy_k b) M R' M' pc'.

  (** the two together: what           's IbA_Len cites for len_k's length-code branch *)
  Definition dist_k_arm_stmt : Prop :=
    forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here dext : Z),
    dist_entry b I0 R M here dext ->
    exists R' M' pc', msteps DPImg.psegs (mkst R (zw dist_E) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ ib_arm_post v (dist_k (code_op here) b) M R' M' pc'.
End Stmt.
End FXG.
