(* ZIB_A (g-residue,           ,           (a)): the STATEMENT of inflate_fast's contract in inflateBack's mode on the
   dsl ASan image, for LEN's fast path; its proof is        's (          (c)). It is J6BP/IfBkSpecp's
   inflate_fast_bk_spec_at (       , P) with        's ASan premises of J6A/IfSpeca.inflate_fast_spec_at, in the
   footprint form:
   - the precondition iff_pre_bkA: IfBkSpecp.iff_pre_bk at ASan's frame of 240 bytes (J6A/InffastCtxa.iff_pre's),
     with InffastCtxa's alignment and pointer facts; the window is the output buffer P0 (no window cells; the state's
     window pointer is P0; strm and next free: J6B/IfwLayout.isl_scalars_w); the fixed tables at LFX / DFX given by
     their codes (inflateBack's are infback.c's own copies);
   - ASan's premises: shbase_ok, shz0 over the state block and the z_stream, shz over the input and the output, shz0
     over the fixed tables, LayoutA.amem_rng for each range (IfSpeca's list without the window);
   - the footprint: rng over each range the call touches (its frame, the z_stream, the state, the input, the output,
     the fixed tables, the image) and over their shadows;
   - the post FPOST_bkA: IfwSpecp.FPOST_w over isl_scalars_w, with ASan's frame (InffastCtxa.FFall) and IfSpeca's msg
     clause (the bytes kept when the model message is kept, else a stored pointer with MsgA.msgA_ok);
   - the model: InfBack.inflate_fast_bk under J6BP/IfBkRunp.ff_ok_bk (a model-only definition). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InffastCtxa MsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require IfSpeca.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6B Require Import IfwLayout. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require IfBkRunp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** InffastCtxa.iff_pre in back mode (IfBkSpecp.iff_pre_bk at ASan's frame) *)
Record iff_pre_bkA (segs : list Segment) (LFX DFX RLO RHI WLO : Z)
       (mem : word -> option byte) (sp : Z) (ra : word)
       (s : inflate_state) (c : icall) (r : iregs)
       (ZP S I0 P0 : Z) : Prop := IFBA {
  iba_ret : ret_ok ra;
  iba_zs_in : cell segs mem (ZP + 0) 8 (I0 + ic_next_in c);
  iba_zs_ain : cell segs mem (ZP + 8) 4 (ic_avail_in c);
  iba_zs_out : cell segs mem (ZP + 24) 8 (P0 + ic_next_out c);
  iba_zs_aout : cell segs mem (ZP + 32) 4 (ic_avail_out c);
  iba_zs_state : cell segs mem (ZP + 56) 8 S;
  iba_scalars : isl_scalars_w segs LFX DFX mem S P0 s;
  iba_codes : cells segs mem (S + 1384) 4 4 1444 (arr_get (is_codes s));
  iba_codes_b : forall i, 0 <= i < 1444 -> 0 <= arr_get (is_codes s) i < 2 ^ 32;
  iba_in : cells segs mem I0 1 1 (arr_len (ic_input c)) (arr_get (ic_input c));
  iba_in_b : forall i, 0 <= i < arr_len (ic_input c) -> 0 <= arr_get (ic_input c) i < 256;
  iba_out : cells segs mem P0 1 1 (arr_len (ic_outbuf c)) (arr_get (ic_outbuf c));
  iba_out_b : forall i, 0 <= i < arr_len (ic_outbuf c) -> 0 <= arr_get (ic_outbuf c) i < 256;
  iba_rod : forall x : word, RLO <= bv_unsigned x < RHI -> mem x = None;
  iba_RO : 0 <= RLO /\ RLO <= DFX /\ DFX + 128 <= RHI /\ RLO <= LFX /\ LFX + 2048 <= RHI /\ RHI <= WLO;
  iba_sp : WLO <= sp /\ sp + 240 < 2 ^ 63;
  iba_ZP : 0 < ZP /\ ZP + 112 < 2 ^ 63;
  iba_S : 0 < S /\ S + 7176 < 2 ^ 63;
  iba_I0 : 0 <= I0 /\ I0 + arr_len (ic_input c) < 2 ^ 63;
  iba_P0 : 0 < P0 /\ P0 + arr_len (ic_outbuf c) < 2 ^ 63;
  iba_o_Z : ZP + 112 <= RLO \/ WLO <= ZP;
  iba_o_S : S + 7176 <= RLO \/ WLO <= S;
  iba_o_P : 0 < arr_len (ic_outbuf c) -> P0 + arr_len (ic_outbuf c) <= RLO \/ WLO <= P0;
  iba_d_spZ : sep sp 240 ZP 112;
  iba_d_spS : sep sp 240 S 7176;
  iba_d_spI : sep sp 240 I0 (arr_len (ic_input c));
  iba_d_spP : sep sp 240 P0 (arr_len (ic_outbuf c));
  iba_d_PZ : sep P0 (arr_len (ic_outbuf c)) ZP 112;
  iba_d_PS : sep P0 (arr_len (ic_outbuf c)) S 7176;
  iba_d_PI : sep P0 (arr_len (ic_outbuf c)) I0 (arr_len (ic_input c));
  iba_d_ZS : sep ZP 112 S 7176;
  iba_d_ZI : sep ZP 112 I0 (arr_len (ic_input c));
  iba_d_SI : sep S 7176 I0 (arr_len (ic_input c));
  iba_map_sp : mapped mem sp 240;
  iba_map_P : mapped mem P0 (arr_len (ic_outbuf c));
  iba_map_Z : mapped mem ZP 112;
  iba_map_S : mapped mem S 7176;
  iba_align : ZP mod 8 = 0 /\ S mod 8 = 0;
  iba_hi : 0 < I0;
  iba_r_in : 0 <= ic_next_in c <= arr_len (ic_input c) /\ 0 <= ic_avail_in c < 2 ^ 32;
  iba_r_out : 0 <= ic_next_out c /\ 0 <= ic_avail_out c /\ ic_next_out c + ic_avail_out c <= arr_len (ic_outbuf c);
  iba_r_start : 0 <= ir_out r - ic_avail_out c <= ic_next_out c;
  iba_r_room : arr_len (ic_outbuf c) < 2 ^ 32;
  iba_r_hold : 0 <= is_hold s < 2 ^ is_bits s;
  iba_r_bits : 0 <= is_bits s < 64;
  iba_r_w : 0 <= is_wsize s < 2 ^ 31 /\ 0 <= is_whave s < 2 ^ 31 /\ 0 <= is_wnext s < 2 ^ 31;
  iba_r_lb : 0 <= is_lenbits s <= 15 /\ 0 <= is_distbits s <= 15;
  iba_r_sane : 0 <= is_sane s < 2 ^ 31;
  iba_r_lencode : match is_lencode s with CDyn ofs => 0 <= ofs <= 1444 | _ => True end;
  iba_r_distcode : match is_distcode s with CDyn ofs => 0 <= ofs <= 1444 | _ => True end;
  (* the fixed tables (inflateBack's are infback.c's own copies) *)
  iba_lfx : forall m : word -> option byte, (forall x : word, RLO <= bv_unsigned x < RHI -> m x = None) ->
            cells segs m LFX 4 4 512 (arr_get lenfix_a);
  iba_dfx : forall m : word -> option byte, (forall x : word, RLO <= bv_unsigned x < RHI -> m x = None) ->
            cells segs m DFX 4 4 32 (arr_get distfix_a);
  iba_fx : 0 < LFX /\ LFX mod 2 = 0 /\ 0 < DFX /\ DFX mod 2 = 0
}.

(** the post (IfwSpecp.FPOST_w at ASan's frame, with IfSpeca's msg clause) *)
Definition FPOST_bkA (segs : list Segment) (LFX DFX : Z)
           (mem : word -> option byte) (sp : Z) (c : icall) (r : iregs) (ZP S I0 P0 : Z)
           (m' : word -> option byte) (w' : iw) : Prop :=
  let ON := arr_len (ic_outbuf c) in
  let c' := w_c w' in let s' := w_s w' in
  w_r w' = r /\ ic_input c' = ic_input c
  /\ (ic_total_in c' = ic_total_in c /\ ic_total_out c' = ic_total_out c /\ ic_adler c' = ic_adler c
      /\ ic_data_type c' = ic_data_type c)
  /\ arr_len (ic_outbuf c') = ON /\ (forall i, 0 <= i < ON -> 0 <= arr_get (ic_outbuf c') i < 256)
  /\ cells segs m' P0 1 1 ON (arr_get (ic_outbuf c'))
  /\ cell segs m' (ZP + 0) 8 (I0 + ic_next_in c') /\ cell segs m' (ZP + 8) 4 (ic_avail_in c')
  /\ cell segs m' (ZP + 24) 8 (P0 + ic_next_out c') /\ cell segs m' (ZP + 32) 4 (ic_avail_out c')
  /\ isl_scalars_w segs LFX DFX m' S P0 s'
  /\ ((ic_msg c' = ic_msg c /\ (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> m' x = mem x))
      \/ (exists p, cell segs m' (ZP + 48) 8 p /\ msgA_ok (ic_msg c') p))
  /\ agree_out (FFall sp P0 ON ZP S) mem m' /\ (forall x, mem x <> None -> m' x <> None)
  /\ 0 <= ic_next_in c' <= arr_len (ic_input c) /\ 0 <= ic_next_out c' <= ON
  /\ 0 <= is_hold s' < 2 ^ is_bits s' /\ 0 <= is_bits s' < 8.

(** the shadow range of [a, a + n) in the footprint *)
Definition rng_sh (RNG : footprint) (a n : Z) : Prop := rng RNG (shadow_of a) (Z.of_nat (nshz a n)).

(** the contract, at any fixed tables LFX / DFX *)
Definition inflate_fast_bk_spec_atA (segs : list Segment) (LFX DFX RLO RHI WLO ENTRY : Z) (RNG : footprint) : Prop :=
  forall (mem : word -> option byte) (sp : Z) (ra : word) (s : inflate_state) (c : icall) (r : iregs)
         (ZP S I0 P0 : Z) (regs : bvmap 5 word),
    iff_pre_bkA segs LFX DFX RLO RHI WLO mem sp ra s c r ZP S I0 P0 ->
    shbase_ok segs mem -> shz0 segs mem S 7176 -> shz0 segs mem ZP 112 ->
    shz segs mem I0 (arr_len (ic_input c)) -> shz segs mem P0 (arr_len (ic_outbuf c)) ->
    shz0 segs mem LFX 2048 -> shz0 segs mem DFX 128 ->
    amem_rng sp 240 -> amem_rng ZP 112 -> amem_rng S 7176 -> amem_rng I0 (arr_len (ic_input c)) ->
    amem_rng P0 (arr_len (ic_outbuf c)) -> amem_rng LFX 2048 -> amem_rng DFX 128 ->
    rng RNG sp 240 -> rng RNG ZP 112 -> rng RNG S 7176 -> rng RNG I0 (arr_len (ic_input c)) ->
    rng RNG P0 (arr_len (ic_outbuf c)) -> rng RNG LFX 2048 -> rng RNG DFX 128 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    rng_sh RNG ZP 112 -> rng_sh RNG S 7176 -> rng_sh RNG I0 (arr_len (ic_input c)) ->
    rng_sh RNG P0 (arr_len (ic_outbuf c)) -> rng_sh RNG LFX 2048 -> rng_sh RNG DFX 128 ->
    0 <= ir_out r < 2 ^ 32 ->
    getr regs 1 = ra -> getr regs 2 = zw (sp + 240) -> getr regs 10 = zw ZP -> getr regs 11 = zw (ir_out r) ->
    IfBkRunp.ff_ok_bk s c r = true ->
    exists R m',
      mstepsF segs RNG (mkst regs (zw ENTRY) mem (seg_rom segs)) (mkst R ra m' (seg_rom segs))
      /\ getr R 2 = zw (sp + 240)
      /\ (forall k : reg, In k IfSpeca.if_kept -> getr R k = getr regs k)
      /\ FPOST_bkA segs LFX DFX mem sp c r ZP S I0 P0 m' (inflate_fast_bk (mkW s c r)).

(** on the dsl ASan image, at infback.c's fixed tables; the read-only range is IbCtx6a's (the one roda_clear clears) *)
Definition inflate_fast_bk_spec6a (RNG : footprint) : Prop :=
  inflate_fast_bk_spec_atA s6a_segs IB_LENFIX IB_DISTFIX RODA_LO RODA_HI AddrA.img_hi
    AddrA.f_inflate_fast RNG.
End FXG.
