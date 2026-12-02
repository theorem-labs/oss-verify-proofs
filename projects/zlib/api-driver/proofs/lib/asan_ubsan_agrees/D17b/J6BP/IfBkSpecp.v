(*         (ZIB_P P-IFW): the inflate_fast contract in inflateBack's mode on P, at any fixed tables
   (inflate_fast_bk_spec_g), for the P arm groups' LEN fast path (J6B/IfBkSpec's statement on P).
   inflateBack calls inflate_fast with the window as its output buffer (infback.c: put inside the window,
   state->window = the same buffer); the model is InfBack.inflate_fast_bk.  The precondition is J6S/InffastCtx's
   iff_pre without the window (no window cells, no window separations; the state's window pointer is the output buffer
   P0), with the state's strm and next fields free (IfwLayout.isl_scalars_w) and the fixed tables at LFX / DFX.  The
   proof runs IfBkRunp's walk on the state with its window emptied (IfBkNowin.snowin), where IfwCtxp.iff_pre_w holds
   at WB = P0, with the window legs IfBk5p's live-output walks and the output copy Ifw5p's do3, and transfers the
   result back (nothing in back mode reads a window array). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InffastCtx IfSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import IfSpec6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require If6_runp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B Require Import IfwLayout IfBkNowin.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP Require Import IfwCtxp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP Require Import IfwSpecp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IfBkRunp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Ifw5p IfBk5p.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Set Implicit Arguments.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
(* InffastCtx.iff_pre in back mode: the window is the output buffer (the state's window pointer is P0) *)
Record iff_pre_bk (segs : list Segment) (LFX DFX RLO RHI WLO : Z)
       (mem : word -> option byte) (sp : Z) (ra : word)
       (s : inflate_state) (c : icall) (r : iregs)
       (ZP S I0 P0 : Z) : Prop := IFB {
  ibp_ret : ret_ok ra;
  ibp_zs_in : cell segs mem (ZP + 0) 8 (I0 + ic_next_in c);
  ibp_zs_ain : cell segs mem (ZP + 8) 4 (ic_avail_in c);
  ibp_zs_out : cell segs mem (ZP + 24) 8 (P0 + ic_next_out c);
  ibp_zs_aout : cell segs mem (ZP + 32) 4 (ic_avail_out c);
  ibp_zs_state : cell segs mem (ZP + 56) 8 S;
  ibp_scalars : isl_scalars_w segs LFX DFX mem S P0 s;
  ibp_codes : cells segs mem (S + 1384) 4 4 1444 (arr_get (is_codes s));
  ibp_codes_b : forall i, 0 <= i < 1444 -> 0 <= arr_get (is_codes s) i < 2 ^ 32;
  ibp_in : cells segs mem I0 1 1 (arr_len (ic_input c)) (arr_get (ic_input c));
  ibp_in_b : forall i, 0 <= i < arr_len (ic_input c) -> 0 <= arr_get (ic_input c) i < 256;
  ibp_out : cells segs mem P0 1 1 (arr_len (ic_outbuf c)) (arr_get (ic_outbuf c));
  ibp_out_b : forall i, 0 <= i < arr_len (ic_outbuf c) -> 0 <= arr_get (ic_outbuf c) i < 256;
  ibp_rod : forall x : word, RLO <= bv_unsigned x < RHI -> mem x = None;
  ibp_RO : 0 <= RLO /\ RLO <= DFX /\ DFX + 128 <= RHI /\ RLO <= LFX /\ LFX + 2048 <= RHI /\ RHI <= WLO;
  ibp_sp : WLO <= sp /\ sp + 112 < 2 ^ 63;
  ibp_ZP : 0 < ZP /\ ZP + 112 < 2 ^ 63;
  ibp_S : 0 < S /\ S + 7176 < 2 ^ 63;
  ibp_I0 : 0 <= I0 /\ I0 + arr_len (ic_input c) < 2 ^ 63;
  ibp_P0 : 0 < P0 /\ P0 + arr_len (ic_outbuf c) < 2 ^ 63;
  ibp_o_Z : ZP + 112 <= RLO \/ WLO <= ZP;
  ibp_o_S : S + 7176 <= RLO \/ WLO <= S;
  ibp_o_P : 0 < arr_len (ic_outbuf c) -> P0 + arr_len (ic_outbuf c) <= RLO \/ WLO <= P0;
  ibp_d_spZ : sep sp 112 ZP 112;
  ibp_d_spS : sep sp 112 S 7176;
  ibp_d_spI : sep sp 112 I0 (arr_len (ic_input c));
  ibp_d_spP : sep sp 112 P0 (arr_len (ic_outbuf c));
  ibp_d_PZ : sep P0 (arr_len (ic_outbuf c)) ZP 112;
  ibp_d_PS : sep P0 (arr_len (ic_outbuf c)) S 7176;
  ibp_d_PI : sep P0 (arr_len (ic_outbuf c)) I0 (arr_len (ic_input c));
  ibp_d_ZS : sep ZP 112 S 7176;
  ibp_d_ZI : sep ZP 112 I0 (arr_len (ic_input c));
  ibp_d_SI : sep S 7176 I0 (arr_len (ic_input c));
  ibp_map_sp : mapped mem sp 112;
  ibp_map_P : mapped mem P0 (arr_len (ic_outbuf c));
  ibp_map_Z : mapped mem ZP 112;
  ibp_map_S : mapped mem S 7176;
  ibp_r_in : 0 <= ic_next_in c <= arr_len (ic_input c) /\ 0 <= ic_avail_in c < 2 ^ 32;
  ibp_r_out : 0 <= ic_next_out c /\ 0 <= ic_avail_out c /\ ic_next_out c + ic_avail_out c <= arr_len (ic_outbuf c);
  ibp_r_start : 0 <= ir_out r - ic_avail_out c <= ic_next_out c;
  ibp_r_room : arr_len (ic_outbuf c) < 2 ^ 32;
  ibp_r_hold : 0 <= is_hold s < 2 ^ is_bits s;
  ibp_r_bits : 0 <= is_bits s < 64;
  ibp_r_w : 0 <= is_wsize s < 2 ^ 31 /\ 0 <= is_whave s < 2 ^ 31 /\ 0 <= is_wnext s < 2 ^ 31;
  ibp_r_lb : 0 <= is_lenbits s <= 15 /\ 0 <= is_distbits s <= 15;
  ibp_r_sane : 0 <= is_sane s < 2 ^ 31;
  ibp_r_lencode : match is_lencode s with CDyn ofs => 0 <= ofs <= 1444 | _ => True end;
  ibp_r_distcode : match is_distcode s with CDyn ofs => 0 <= ofs <= 1444 | _ => True end;
  (* the fixed tables (inflateBack's are infback.c's own copies) *)
  ibp_lfx : forall m : word -> option byte, (forall x : word, RLO <= bv_unsigned x < RHI -> m x = None) ->
            cells segs m LFX 4 4 512 (arr_get lenfix_a);
  ibp_dfx : forall m : word -> option byte, (forall x : word, RLO <= bv_unsigned x < RHI -> m x = None) ->
            cells segs m DFX 4 4 32 (arr_get distfix_a);
  ibp_fx : 0 < LFX /\ LFX mod 2 = 0 /\ 0 < DFX /\ DFX mod 2 = 0
}.
End FXG.
Unset Implicit Arguments.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* the emptied-window state meets IfwCtxp's precondition at WB = P0 *)
Lemma iff_pre_of_bk : forall segs LFX DFX RLO RHI WLO mem sp ra s c r ZP S I0 P0,
  iff_pre_bk segs LFX DFX RLO RHI WLO mem sp ra s c r ZP S I0 P0 ->
  iff_pre_w segs LFX DFX RLO RHI WLO mem sp ra (snowin s) c r ZP S I0 P0 P0.
Proof.
  intros segs LFX DFX RLO RHI WLO mem sp ra s c r ZP S I0 P0 B.
  pose proof (ibp_P0 B) as HP. pose proof (ibp_r_out B) as HO. pose proof (ibp_d_spP B) as D1.
  pose proof (ibp_d_PZ B) as D2. pose proof (ibp_d_PS B) as D3.
  destruct B. constructor; try assumption.
  all: clear - HP HO D1 D2 D3; unfold sep, cells in *; cbn [snowin iset_window is_window arr_len arr_make arr_init fst] in *; first [ intros; lia | lia ].
Qed.

(* the checker and the loop do not see the window *)
Lemma xagree_snowin : forall s c r, xagree (ffx_of s c r) (ffx_of (snowin s) c r).
Proof. intros s c r. repeat split; reflexivity. Qed.

Lemma ff_ok_bk_snowin : forall s c r, ff_ok_bk (snowin s) c r = ff_ok_bk s c r.
Proof.
  intros s c r. unfold ff_ok_bk, loop_ok_bk.
  change (ff0_of (snowin s) c) with (ff0_of s c).
  apply iterZ_ext. intros f. cbv beta.
  rewrite (trip_ok_agree (ffx_of s c r) (ffx_of (snowin s) c r) s (snowin s)) by (apply xagree_snowin || apply sagree_snowin).
  rewrite (fast_trip_bk_agree (ffx_of s c r) (ffx_of (snowin s) c r) s (snowin s)) by (apply xagree_snowin || apply sagree_snowin).
  reflexivity.
Qed.

Lemma ff_loop_bk_snowin : forall s c r, ff_loop_bk (snowin s) c r = ff_loop_bk s c r.
Proof.
  intros s c r. unfold ff_loop_bk.
  change (ff0_of (snowin s) c) with (ff0_of s c).
  apply iterZ_ext. intros f. cbv beta.
  rewrite (fast_trip_bk_agree (ffx_of s c r) (ffx_of (snowin s) c r) s (snowin s)) by (apply xagree_snowin || apply sagree_snowin).
  reflexivity.
Qed.

Lemma inflate_fast_bk_snowin : forall s c r,
  inflate_fast_bk (mkW (snowin s) c r)
  = mkW (snowin (w_s (inflate_fast_bk (mkW s c r)))) (w_c (inflate_fast_bk (mkW s c r))) r.
Proof.
  intros s c r. rewrite !inflate_fast_bk_eq, ff_loop_bk_snowin.
  destruct (ff_loop_bk s c r) as [f [[md [msg|]]|]]; reflexivity.
Qed.

Lemma inflate_fast_bk_eta : forall s c r,
  inflate_fast_bk (mkW s c r) = mkW (w_s (inflate_fast_bk (mkW s c r))) (w_c (inflate_fast_bk (mkW s c r))) r.
Proof.
  intros s c r. rewrite inflate_fast_bk_eq.
  destruct (ff_loop_bk s c r) as [f [[md [msg|]]|]]; reflexivity.
Qed.

Lemma FPOST_snowin : forall segs LFX DFX MSGA mem sp c r ZP S I0 P0 WB m' s' c' r',
  FPOST_w segs LFX DFX MSGA mem sp c r ZP S I0 P0 WB m' (mkW (snowin s') c' r') ->
  FPOST_w segs LFX DFX MSGA mem sp c r ZP S I0 P0 WB m' (mkW s' c' r').
Proof. intros segs LFX DFX MSGA mem sp c r ZP S I0 P0 WB m' s' c' r' H. exact H. Qed.

(* IfSpecp's contract in back mode *)
Definition inflate_fast_bk_spec_at (segs : list Segment) (LFX DFX RLO RHI WLO ENTRY : Z) (MSGA : Z -> Z) : Prop :=
  forall (mem : word -> option byte) (sp : Z) (ra : word) (s : inflate_state) (c : icall) (r : iregs)
         (ZP S I0 P0 : Z) (regs : bvmap 5 word),
    iff_pre_bk segs LFX DFX RLO RHI WLO mem sp ra s c r ZP S I0 P0 ->
    cell segs mem (ZP + 48) 8 (MSGA (ic_msg c)) ->
    0 <= ir_out r < 2 ^ 32 ->
    getr regs 1 = ra -> getr regs 2 = zw (sp + 112) -> getr regs 10 = zw ZP -> getr regs 11 = zw (ir_out r) ->
    ff_ok_bk s c r = true ->
    exists R m',
      msteps segs (mkst regs (zw ENTRY) mem (seg_rom segs)) (mkst R ra m' (seg_rom segs))
      /\ getr R 2 = zw (sp + 112)
      /\ (forall k : reg, In k if_kept -> getr R k = getr regs k)
      /\ FPOST_w segs LFX DFX MSGA mem sp c r ZP S I0 P0 P0 m' (inflate_fast_bk (mkW s c r)).

(* at any fixed tables LFX / DFX (their codes are premises, iff_pre_bk's ibp_lfx / ibp_dfx) *)
Definition inflate_fast_bk_spec_g (LFX DFX : Z) : Prop :=
  inflate_fast_bk_spec_at DPImg.psegs LFX DFX ROD6P_LO ROD6P_HI IMG6P_TOP A6P_INFLATE_FAST msg6p_addr.
Definition inflate_fast_bk_spec6p : Prop := inflate_fast_bk_spec_g is6_LENFIX is6_DISTFIX.

Theorem inflate_fast_bk_spec_g_ok : forall LFX DFX, inflate_fast_bk_spec_g LFX DFX.
Proof.
  intros LFX DFX. unfold inflate_fast_bk_spec_g, inflate_fast_bk_spec_at, A6P_INFLATE_FAST.
  intros mem sp ra s c r ZP S I0 P0 regs B Hmsg Hir H1 H2 H10 H11 Hok.
  pose proof (iff_pre_of_bk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B) as C0.
  rewrite <- ff_ok_bk_snowin in Hok.
  symex_pc_lit. change (seg_rom DPImg.psegs) with s6p_rom.
  destruct (inflate_fast_bk_correct C0 (IfBk5p.wleg_bk_1fa84 C0) (IfBk5p.wleg_bk_1fb44 C0) (IfBk5p.wleg_bk_1fb80 C0)
              (IfBk5p.wleg2_bk C0) (IfBk5p.w3_bk C0) (IfBk5p.w3c00_bk C0) (Ifw5p.do3 C0)
              regs H1 H2 H10 H11 Hir Hmsg Hok) as (R & m' & Hms & H2' & Hk & HP).
  exists R, m'. split; [exact Hms|]. split; [exact H2'|]. split; [exact Hk|].
  rewrite inflate_fast_bk_snowin in HP. rewrite inflate_fast_bk_eta.
  exact (FPOST_snowin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP).
Qed.

Theorem inflate_fast_bk_spec6p_ok : inflate_fast_bk_spec6p.
Proof. exact (inflate_fast_bk_spec_g_ok is6_LENFIX is6_DISTFIX). Qed.
End FXG.
