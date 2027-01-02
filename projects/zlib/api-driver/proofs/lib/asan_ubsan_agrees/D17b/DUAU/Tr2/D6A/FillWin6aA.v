(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                              1 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(*         (ASan deflate side,           ): fill_window on the dsl ASan image (AddrAU.f_fill_window, 3024 bytes, a
   320-byte frame), part A, the twin of                 On ASan, read_buf and slide_hash's two loops are inlined into
   fill_window, and every load and store checks its shadow byte first; each check reads 0 here, so the slow paths and
   the reports are never reached.
   - The frame of reference: fw_pre over the 320-byte frame and the 4096-byte window below it that __asan_memcpy /
     __asan_memset use (FW_STK); SHW, the shadow facts the walk reads; FWAM, the regions' LowMem / HighMem band.
   - The frame: FWSA (the 13 saved registers), FWL (the 20 slots the prologue fills and the fast paths read back),
     FWX (the 3 slots each pass of the loop refills). The slots only the slow paths read are not tracked.
   - RI as U's, with FWSA and FWL for U's saved-register frame and the stack entry of LF over FW_STK.
   - the lia and symex-side tactics the walk files share (FillWin6aP, B, C, D, E hold the pieces). *)
(* BOTH twin (                       ,           's piece                             ; from the ASan text above,
   F/lead/tree D6A/FillWin6aA.v 44450766): the comments above are the ASan text's. In the both image fill_window is
   AddrAU.f_fill_window =        , 3068 bytes (both-patched.dis          l.97264), and it CALLS read_buf (+0x4a4;
   ASan inlined it) besides __asan_memcpy (+0x1fc) and __asan_memset (+0x9a8, +0xa10); slide_hash stays inlined.
   The numbers below that differ from the ASan text, each read on the both listing (                                      ):
   - the frame FW_FRAME 288 (        `add sp,sp,-288`), ra and s0 - s11 at sp - 8 .. sp - 104 as on ASan;
   - FW_STK 4464 = 288 + ReadBufK6a.RB_STK6A (read_buf's frame and __asan_memcpy's window below it: the deepest callee);
   - the slots the prologue fills and the loop reads back (fl_list1 / fl_list2: sp - 288 .. sp - 224 and sp - 208 ..
     sp - 112, from the prologue         ..        ), the one slot the loop writes before it reads it (sp - 216, `more`,
            ; fx_list with its value), and the loop head's registers (LREGSC / LREGSA at f + 0x14c);
   - the stops of the pieces (fwCA), from the both skeleton (                                     ).
   r5 (          ): LREGSA without a4 / a6 / a7 (not live at the loop head; read_buf's call clobbers them); NEW
   LREGSP / LPP / LREGSP_via, the three shadow offsets the head computes (s2 s4 s6), for the pieces after it. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem TreeMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ReadBufK6a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_FillWin6aA () := KReplay.lz_vm "##rYI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C>!t4Z4D17b4DUAU3Tr23D6A:FillWin6aA3FXG4Walk2RI!t0~Walk4CSTLC9!t2Z2E16MemRel9!s7$_outK!wa;4list02!x%<4prod00I!yY=Z!yw/!sd81C56Stdlib6ZArith6BinInt1Z3subC<!vjw6FW_STK!{a>Z!{<I1!vYB1C!sF15Logic3notI!s?72eq!vN>!|7'2!xk_!u|'Mem5fp_sp!w$n6Segs6a8s6a_segs!uZ83and00!xc<2le!y#=pow!urj4fp_S!xn@!zV>add!tU_8DSLayout8dsl_SIZE!uKnW!vx>t!u+ip_window!v?=mulC!#7sw9ds_w_size!{jnPV!v6h6p_prev!tgnHD!tgkhead!wXy<ds_hash!w[o7fp_strm!utk!srdZ!{a'z!}gq5fp_IN!tih5zp_in!xRl6ZIface7arr_len!yRy8cs_input!t,y7ds!xi%!t+l!x$'!v@$wf_wsr!xxnwf!tx}hsr!t'y5wf_ni!x/y:cs_next!{?o!u34a!u3z;cs_avail!u4|8wf_inlen!zBj9apart_get!swj:fw_regions!#FS;3nat!#Gm=!sE$!#Foj8fp_!uZ$C4!#@H%9micromega;ZifyClasses;rew_iff_rev!#I72Peano2l!siC5mkrelI!uM@!#G'<6of_nat!sF34Znat5Nat2Z6inj_l!#Nx2!#Jd+!#F<<>pow_pos_nonneg!#Hr74True!tn>:pow!sf9!uY,:comparison!sp>7!sL%eI!vm5:ZM!vx,!s\$!xh$!#P}-!#N270K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool!#Vb>!sF$1!t@A=!t@0C!y7<4findC!#TM;length!#>Oj!#4W%!t;'5Lists7ListDef3nth!#\U~alk<RI_transpor!#8__!#\]%:in_franges!}W@3!sD@2!}WF8!sJF6!sJF5!|BE4!sIE2!sIE3!}0I3!u&F!v>G3!#\j8or!#6Y3!s@%5Fals!#dh~!#dh%LF!t0~Walk:zst_keep_S!{7fAdisj!{9'_cons!s{f@!s{0nil!v1~!v11W!zfE5!t[~Walk;!t[+PV!t9~!t91HD!w%~!w%1Z!uK~!uK1IN".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(* the shadow-byte reads of a run close from the shz0 / stk_shz0 facts on its memory *)
Local Ltac symex_read_hook ::= sh_rd.
Notation zstR := (zst s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc) (only parsing).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition FW_FRAME : Z := 288.
(* the frame and the window below it of the deepest callee: read_buf (ReadBufK6a.RB_STK6A, its frame and
   __asan_memcpy's window) *)
Definition FW_STK : Z := FW_FRAME + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A.
Lemma FW_STK_val : FW_STK = 4464.
Proof. reflexivity. Qed.

(** the shadow facts the walk reads (and the callees need, Callee6a r3): the runtime's cells (RtCellsA), the crc
    tables' shadow, zero shadow over the state, the window, prev, head and the stream, addressable input, the stack, and
    the 64-aligned shadow windows around the window and the input (__asan_memcpy / __asan_memset's ranges) *)
Definition SHW (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (sp : Z) (m : word -> option byte) : Prop :=
  rt_cellsA m /\ ck_tabs_shz0 m
  /\ shz0 s6a_segs m S dsl_SIZE
  /\ shz0 s6a_segs m (p_window p) (2 * ds_w_size ds) /\ shz0 s6a_segs m (p_prev p) (2 * ds_w_size ds)
  /\ shz0 s6a_segs m (p_head p) (2 * ds_hash_size ds) /\ shz0 s6a_segs m (p_strm p) zsl_SIZE
  /\ (forall P' len', zp_in zp <= P' -> P' + len' <= zp_in zp + arr_len (cs_input (ds_strm ds)) -> 0 < len' ->
      shz s6a_segs m P' len')
  /\ stk_shz0 s6a_segs m sp FW_STK
  /\ rwin m (p_window p) (2 * ds_w_size ds)
  (* (B) NULL next_in (unit-d; DeflKitA6a's AF6a guard): only a non-empty input has a window *)
  /\ (0 < arr_len (cs_input (ds_strm ds)) -> rwin m (zp_in zp) (arr_len (cs_input (ds_strm ds)))).

(** the regions' band (DUA/LayoutA) *)
Definition FWAM (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (sp : Z) : Prop :=
  amem_rng S dsl_SIZE /\ amem_rng (p_window p) (2 * ds_w_size ds) /\ amem_rng (p_prev p) (2 * ds_w_size ds)
  /\ amem_rng (p_head p) (2 * ds_hash_size ds) /\ amem_rng (p_strm p) zsl_SIZE
  /\ amem_rng (zp_in zp) (arr_len (cs_input (ds_strm ds)))
  /\ HIGHMEM_LO + FW_STK <= sp /\ sp <= 2 ^ 47.

(** SHW across any change at LowMem / HighMem addresses outside the image *)
Lemma SHW_agree : forall S p zp ds sp (Fc : franges) (m m' : word -> option byte),
  SHW S p zp ds sp m -> FWAM S p zp ds sp -> 0 < ds_w_size ds -> 0 < ds_hash_size ds ->
  agree_out Fc m m' -> (forall x, in_franges Fc x -> x < SHB \/ HIGHMEM_LO <= x) ->
  (forall x, in_franges Fc x -> ~ (IMG6A_LO <= x < IMG6A_HI)) ->
  SHW S p zp ds sp m'.
Proof.
  intros S p zp ds sp Fc m m' (RTC & TB & H1 & H2 & H3 & H4 & H5 & H6 & H7 & WW & WIN)
         (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8) Hws Hhs Hag NG NIx.
  unfold amem_rng, SHB, HIGHMEM_LO in A1, A2, A3, A4, A5, A6. unfold HIGHMEM_LO, FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK in A7.
  unfold SHW. unfold dsl_SIZE, zsl_SIZE, FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK in *.
  split; [exact (rt_cellsA_agree Fc m m' RTC Hag NIx)|].
  split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]].
  - destruct TB as (T1 & T2 & T3). unfold ck_tabs_shz0.
    split; [|split].
    + eapply shz0_agree; [exact Hag | | exact T1]; apply nogap_apart_shadow; [exact NG | lia | lia | lia].
    + eapply shz0_agree; [exact Hag | | exact T2]; apply nogap_apart_shadow; [exact NG | lia | lia | lia].
    + eapply shz0_agree; [exact Hag | | exact T3]; apply nogap_apart_shadow; [exact NG | lia | lia | lia].
  - eapply shz0_agree; [exact Hag | | exact H1]; apply nogap_apart_shadow; [exact NG | | | ]; lia.
  - eapply shz0_agree; [exact Hag | | exact H2]; apply nogap_apart_shadow; [exact NG | | | ]; lia.
  - eapply shz0_agree; [exact Hag | | exact H3]; apply nogap_apart_shadow; [exact NG | | | ]; lia.
  - eapply shz0_agree; [exact Hag | | exact H4]; apply nogap_apart_shadow; [exact NG | | | ]; lia.
  - eapply shz0_agree; [exact Hag | | exact H5]; apply nogap_apart_shadow; [exact NG | | | ]; lia.
  - intros P' len' HP1 HP2 Hpos. eapply shz_agree; [ | exact Hpos | exact Hag | | exact (H6 P' len' HP1 HP2 Hpos)]; [lia |].
    apply nogap_apart_shadow; [exact NG | | | ]; lia.
  - eapply stk_shz0_agree; [exact Hag | | exact H7]; apply nogap_apart_shadow; [exact NG | | | ]; lia.
  - exact (rwin_agree Fc m m' _ _ WW Hag NG).
  - intros Hl. exact (rwin_agree Fc m m' _ _ (WIN Hl) Hag NG).
Qed.

(** the zero shadow of two adjacent granule-aligned ranges is the zero shadow of their union *)
Lemma shz0_app : forall (m : word -> option byte) P a b,
  shz0 s6a_segs m P a -> shz0 s6a_segs m (P + a) b -> 0 <= P -> P mod 8 = 0 -> a mod 8 = 0 -> 0 < a -> 0 < b ->
  P + a + b <= 2 ^ 60 ->
  shz0 s6a_segs m P (a + b).
Proof.
  intros m P a b HA HB HP HP8 Ha8 Ha Hb HT. unfold shz0, Arr.u8ro, Mem.bytes_at in *.
  destruct HA as (A0 & A1 & A2). destruct HB as (B0 & B1 & B2). rewrite repeat_length in A1, A2, B1, B2.
  assert (NE : forall x l, 0 <= x -> 0 < l -> Z.of_nat (nshz x l) = (x + l - 1) / 8 - x / 8 + 1).
  { intros x l Hx Hl. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). reflexivity. }
  pose proof (NE P a HP Ha) as NA. pose proof (NE (P + a) b ltac:(lia) Hb) as NB. pose proof (NE P (a + b) HP ltac:(lia)) as NAB.
  assert (Ea : (P + a) / 8 = P / 8 + a / 8) by (Z.div_mod_to_equations; lia).
  unfold shadow_of in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  rewrite Ea in B0, B1, B2. rewrite repeat_length.
  split; [Z.div_mod_to_equations; lia|].
  split; [Z.div_mod_to_equations; lia|].
  intros i Hi. rewrite nth_error_repeat by exact Hi.
  destruct (Nat.lt_ge_cases i (nshz P a)) as [Hl|Hg].
  - specialize (A2 i Hl). rewrite nth_error_repeat in A2 by exact Hl. exact A2.
  - set (j := (i - nshz P a)%nat).
    assert (Hj : (j < nshz (P + a) b)%nat).
    { subst j. apply Nat2Z.inj_lt. rewrite Nat2Z.inj_sub by lia. Z.div_mod_to_equations. lia. }
    specialize (B2 j Hj). rewrite nth_error_repeat in B2 by exact Hj.
    replace (P / 8 + SHB + Z.of_nat i) with (P / 8 + a / 8 + SHB + Z.of_nat j) by
      (subst j; rewrite Nat2Z.inj_sub by lia; Z.div_mod_to_equations; lia).
    exact B2.
Qed.

(** a frame slot through a store to another slot, and its own store; the offsets are numerals, checked by computation *)
Lemma cell_wo_sp : forall (m : word -> option byte) (sp c d : Z) v bs,
  cell s6a_segs m (sp + c) 8 v -> 288 <= sp <= 2 ^ 63 -> length bs = 8%nat ->
  (-288 <=? c) && (c + 8 <=? 0) && (-288 <=? d) && (d + 8 <=? 0) && ((c + 8 <=? d) || (d + 8 <=? c)) = true ->
  cell s6a_segs (wbytes m (zw (sp + d)) bs) (sp + c) 8 v.
Proof.
  intros m sp c d v bs Hc Hsp Hl Hb. rewrite !Bool.andb_true_iff, Bool.orb_true_iff, !Z.leb_le in Hb.
  apply cell_write_other; [exact Hc | lia | cbn; lia | lia | rewrite Hl; cbn; lia | rewrite Hl; cbn; lia].
Qed.

Lemma cell_ws_sp : forall (m : word -> option byte) (sp c : Z) v,
  288 <= sp <= 2 ^ 63 -> (-288 <=? c) && (c + 8 <=? 0) = true ->
  cell s6a_segs (wbytes m (zw (sp + c)) (Z_to_le_bytes 8 v)) (sp + c) 8 v.
Proof.
  intros m sp c v Hsp Hb. rewrite !Bool.andb_true_iff, !Z.leb_le in Hb. apply cell_write_same; cbn; lia.
Qed.
(* decided syntactically on the offsets: a failed unification of two zw terms can reduce bitvectors for a long time *)
(** lia without the disjunctions in context (each one splits lia's search): they are kept as [hidden] and tried one
    at a time *)
Definition hidden (P : Prop) : Prop := P.
Lemma hide : forall P : Prop, P -> hidden P. Proof. intros P H; exact H. Qed.
End FXG.
Ltac fwa_hide := repeat match goal with H : _ \/ _ |- _ => apply hide in H end.
Ltac fwa_unhide := unfold hidden in *.
Ltac fwa_lia :=
  first [ lia
        | Z.div_mod_to_equations; lia
        | match goal with H : hidden ?P |- _ =>
            solve [ let H' := fresh "UH" in pose proof (H : P) as H'; first [lia | Z.div_mod_to_equations; lia] ] end ].

(** a read whose value carries a division (lia alone does not see through the flag above) *)
Ltac fwa_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : rdn sg m (zw a) n = Some (Z_to_le_bytes n _) |- _ =>
          eapply symex_read_le;
            [exact H | first [reflexivity | rewrite Z.mod_small; [first [reflexivity | lia] | Z.div_mod_to_equations; lia]]]
      end
  end.

(** a symex side goal *)
Ltac fwa_close :=
  cbn [fam] in *; change (2 ^ 1) with 2 in *;
  first [ assumption | fam_bounds | sh_rd | symex_read_auto | fwa_rd | symex_sok_auto | symex_store_auto | zcond_close
        | rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | fwa_lia ].

(* decided syntactically on the offsets: a failed unification of two zw terms can reduce bitvectors for a long time *)
Ltac frame_tower Hsp :=
  lazymatch goal with
  | |- cell _ (wbytes ?m (zw (?s + ?d)) ?bs) (?s + ?c) 8 ?v =>
      tryif constr_eq c d then (apply (cell_ws_sp m s c v); [exact Hsp | reflexivity])
      else (apply (cell_wo_sp m s c d v bs); [frame_tower Hsp | exact Hsp | apply length_Z_to_le_bytes | reflexivity])
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.
Variable ROM : (word -> option byte) -> Prop.
Hypothesis Hret : ret_ok ra.
Hypothesis HFW : fw_pre s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc FW_STK mem S sp p zp ds.
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6a ROM.
Hypothesis HUB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.ub_pre S p zp.
Hypothesis HSHW : SHW S p zp ds sp mem.
Hypothesis HAM : FWAM S p zp ds sp.

Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation SP := (sp - 288).

(* the bytes the walk may change: U's list, with the stack entry over FW_STK.  zlib 1.4 (mmap-port           , on
               's        of       ): (S + 5952, 12) = high_water (8 bytes) and slid (4 bytes at 5960, set to 1 by
   slide_hash's `sw a1,0(a0)` at         = f + 0x38c); was (S + 5952, 8). U's D6U/FillWin6uA.LF has the same form *)
Definition LF : franges :=
  [(sp - FW_STK, FW_STK); (S + 128, 4); (S + 152, 8); (S + 172, 12); (S + 5932, 4); (S + 5952, 12);
   (W, 2 * ws); (PV, 2 * ws); (HD, 2 * hs); (strm, 24); (strm + 96, 8)].

Hypothesis HLFimg : forall x, in_franges LF x -> IMG6A_LO <= x < IMG6A_HI -> False.

(** frame slots: 8-byte cells at sp + c (c < 0), in the form a run reads them *)
Fixpoint slots (m : word -> option byte) (l : list (Z * Z)) : Prop :=
  match l with [] => True | (c, v) :: l' => cell s6a_segs m (sp + c) 8 v /\ slots m l' end.

Definition slots_in (l : list (Z * Z)) (lo hi : Z) : bool := forallb (fun cv => (lo <=? fst cv) && (fst cv + 8 <=? hi)) l.

Lemma slots_agree : forall l lo hi (F : franges) m m',
  slots m l -> slots_in l lo hi = true -> agree_out F m m' -> disj_franges F (sp + lo) (hi - lo) ->
  288 <= sp <= 2 ^ 63 -> -288 <= lo -> hi <= 0 -> slots m' l.
Proof.
  induction l as [|[c v] l IH]; intros lo hi F m m' Hs Hin Hag Hd Hsp Hlo Hhi; [exact I|].
  destruct Hs as [Hc Hs]. cbn [slots_in forallb fst] in Hin. apply andb_prop in Hin as [Hc1 Hin].
  apply andb_prop in Hc1 as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
  split; [|exact (IH lo hi F m m' Hs Hin Hag Hd Hsp Hlo Hhi)].
  eapply (cell_agree_out s6a_segs F m m'); [exact Hag | intros x Hx; apply Hd; cbn in Hx; lia | lia | cbn; lia | exact Hc].
Qed.

Lemma slots_write : forall l lo hi m (b : Z) bs,
  slots m l -> slots_in l lo hi = true -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  (b + Z.of_nat (length bs) <= sp + lo \/ sp + hi <= b) ->
  288 <= sp <= 2 ^ 63 -> -288 <= lo -> hi <= 0 -> slots (wbytes m (zw b) bs) l.
Proof.
  induction l as [|[c v] l IH]; intros lo hi m b bs Hs Hin Hb0 Hb1 Hd Hsp Hlo Hhi; [exact I|].
  destruct Hs as [Hc Hs]. cbn [slots_in forallb fst] in Hin. apply andb_prop in Hin as [Hc1 Hin].
  apply andb_prop in Hc1 as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
  split; [|exact (IH lo hi m b bs Hs Hin Hb0 Hb1 Hd Hsp Hlo Hhi)].
  apply cell_write_other; [exact Hc | lia | cbn; lia | lia | lia | cbn; lia].
Qed.

(** the saved registers ra, s0 - s11 at SP + 312 .. SP + 216 *)
Definition fs_list : list (Z * Z) :=
  [(-104, bv_unsigned (getr regs0 27)); (-96, bv_unsigned (getr regs0 26)); (-88, bv_unsigned (getr regs0 25));
   (-80, bv_unsigned (getr regs0 24)); (-72, bv_unsigned (getr regs0 23)); (-64, bv_unsigned (getr regs0 22));
   (-56, bv_unsigned (getr regs0 21)); (-48, bv_unsigned (getr regs0 20)); (-40, bv_unsigned (getr regs0 19));
   (-32, bv_unsigned (getr regs0 18)); (-24, bv_unsigned (getr regs0 9)); (-16, bv_unsigned (getr regs0 8));
   (-8, bv_unsigned ra)].
Definition FWSA (m : word -> option byte) : Prop := slots m fs_list.

(** BOTH: the 22 slots the prologue fills (        ..        ) and the loop reads back, by the both code's own
    computation (                                      ): sp - 288 .. sp - 224 (fl_list1) and sp - 208 .. sp - 112
    (fl_list2); the granule offsets `x land 7 + 3` are the slow paths' bounds, kept as the code computes them *)
Definition fl_list1 : list (Z * Z) :=
  [(-288, Z.land (S + 80) 7 + 3); (-280, Z.land (S + 180) 7 + 3); (-272, Z.land (S + 172) 7 + 3); (-264, S + 140);
   (-256, S + 144); (-248, S + 5960); (-240, S + 132); (-232, S + 176); (-224, S + 152)].
Definition fl_list2 : list (Z * Z) :=
  [(-208, ws + -262); (-200, (S + 104) / 2 ^ 3 + 2147450880); (-192, S + 104); (-184, S + 172); (-176, ws);
   (-168, (S + 80) / 2 ^ 3 + 2147450880); (-160, S + 80); (-152, S / 2 ^ 3 + 2147450880);
   (-144, (S + 96) / 2 ^ 3 + 2147450880); (-136, S + 96); (-128, S); (-120, (S + 180) / 2 ^ 3 + 2147450880);
   (-112, (S + 172) / 2 ^ 3 + 2147450880)].
Definition FWL (m : word -> option byte) : Prop := slots m fl_list1 /\ slots m fl_list2.

(** BOTH: the one slot the loop writes before it reads it back: sp - 216, `more` (        `sd a5,72(sp)`, read
    after __asan_memcpy); its value is the pass's, so FWX takes it *)
Definition fx_list (v : Z) : list (Z * Z) := [(-216, v)].
Definition FWX (m : word -> option byte) (v : Z) : Prop := slots m (fx_list v).

Lemma fs_in : slots_in fs_list (-104) 0 = true. Proof. reflexivity. Qed.
Lemma fl_in1 : slots_in fl_list1 (-288) (-216) = true. Proof. reflexivity. Qed.
Lemma fl_in2 : slots_in fl_list2 (-208) (-104) = true. Proof. reflexivity. Qed.
Lemma fx_in : forall v, slots_in (fx_list v) (-216) (-208) = true. Proof. intros v. reflexivity. Qed.

(** the whole frame across a change outside it, and the loop slots' stores *)
Lemma FWSA_agree : forall F m m', FWSA m -> agree_out F m m' -> disj_franges F (sp - 288) 288 -> 4464 <= sp <= 2 ^ 63 ->
  FWSA m'.
Proof.
  intros F m m' H Hag Hd Hsp. eapply (slots_agree fs_list (-104) 0 F m m' H fs_in Hag); [|lia|lia|lia].
  intros x Hx. apply Hd. lia.
Qed.

Lemma FWL_agree : forall F m m', FWL m -> agree_out F m m' -> disj_franges F (sp - 288) 288 -> 4464 <= sp <= 2 ^ 63 ->
  FWL m'.
Proof.
  intros F m m' [H1 H2] Hag Hd Hsp. split.
  - eapply (slots_agree fl_list1 (-288) (-216) F m m' H1 fl_in1 Hag); [|lia|lia|lia]. intros x Hx. apply Hd. lia.
  - eapply (slots_agree fl_list2 (-208) (-104) F m m' H2 fl_in2 Hag); [|lia|lia|lia]. intros x Hx. apply Hd. lia.
Qed.

Lemma FWX_agree : forall F m m' v, FWX m v -> agree_out F m m' -> disj_franges F (sp - 288) 288 ->
  4464 <= sp <= 2 ^ 63 -> FWX m' v.
Proof.
  intros F m m' v H Hag Hd Hsp. eapply (slots_agree (fx_list v) (-216) (-208) F m m' H (fx_in v) Hag); [|lia|lia|lia].
  intros x Hx. apply Hd. lia.
Qed.

Lemma FWSA_slot : forall m (b : Z) bs, FWSA m -> sp - 216 <= b -> b + Z.of_nat (length bs) <= sp - 208 ->
  4464 <= sp <= 2 ^ 63 -> FWSA (wbytes m (zw b) bs).
Proof. intros m b bs H Hb1 Hb2 Hsp. eapply (slots_write fs_list (-104) 0 m b bs H fs_in); lia. Qed.

Lemma FWL_slot : forall m (b : Z) bs, FWL m -> sp - 216 <= b -> b + Z.of_nat (length bs) <= sp - 208 ->
  4464 <= sp <= 2 ^ 63 -> FWL (wbytes m (zw b) bs).
Proof.
  intros m b bs [H1 H2] Hb1 Hb2 Hsp. split.
  - eapply (slots_write fl_list1 (-288) (-216) m b bs H1 fl_in1); lia.
  - eapply (slots_write fl_list2 (-208) (-104) m b bs H2 fl_in2); lia.
Qed.

(** U's state relation, with the ASan frame *)
Definition CSTL (s : deflate_state) : Prop :=
  arr_len (ds_window s) = 2 * ws /\ arr_len (ds_prev s) = ws /\ arr_len (ds_head s) = hs
  /\ cs_input (ds_strm s) = cs_input (ds_strm ds) /\ ds_wrap s = ds_wrap ds
  /\ ds_w_size s = ws /\ ds_hash_size s = hs.

Definition RI (m : word -> option byte) (s : deflate_state) : Prop :=
  zstR m S p zp s /\ FWSA m /\ FWL m
  /\ mapped m (sp - FW_STK) FW_STK /\ mapped m S dsl_SIZE /\ mapped m W (2 * ws)
  /\ mapped m PV (2 * ws) /\ mapped m HD (2 * hs) /\ mapped m strm zsl_SIZE
  /\ agree_out LF mem m /\ (forall x, mem x <> None -> m x <> None) /\ ROM m.

Local Ltac open_fw := open_fwpre HFW; unfold FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK in *.
Local Ltac apart i j := apart_of HFW i j.

(** every byte LF holds is in LowMem / HighMem, and so is every region *)
Lemma LF_band : forall x, in_franges LF x -> x < SHB \/ HIGHMEM_LO <= x.
Proof.
  intros x Hx. pose proof HAM as (A1 & A2 & A3 & A4 & A5 & _ & A7 & A8).
  unfold LF in Hx. cbn [in_franges] in Hx. unfold amem_rng, SHB, HIGHMEM_LO, FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK, dsl_SIZE, zsl_SIZE in *. lia.
Qed.

(** SHW on any memory RI relates to mem *)
Lemma SHW_RI : forall m s, RI m s -> SHW S p zp ds sp m.
Proof.
  intros m s HRI. pose proof HRI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hag & _). open_fw.
  apply (SHW_agree S p zp ds sp LF mem m HSHW HAM ltac:(lia) ltac:(lia) Hag LF_band).
  intros x Hx Hi. exact (HLFimg x Hx Hi).
Qed.

(* [comment removed for export] *)
Lemma RI_transport : forall m m' s s' (G : franges),
  RI m s -> CSTL s ->
  agree_out G m m' -> (forall x, in_franges G x -> in_franges LF x) ->
  (forall x, m x <> None -> m' x <> None) ->
  dsl_scalars s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc m' S p s' ->
  dsl_windowA s6a_segs m' p s' -> dsl_prevA s6a_segs m' p s' -> dsl_headA s6a_segs m' p s' ->
  zsl_scalars s6a_segs m' strm zp S (ds_strm s') -> zsl_input s6a_segs m' zp (ds_strm s') ->
  disj_franges G SP 288 ->
  RI m' s'.
Proof.
  intros m m' s s' G (Hz & Hfs & Hfl & M1 & M2 & M3 & M4 & M5 & M6 & Hag & Hgr & Hrom) HC HagG HGLF Hgr'
         Hsc' Hw' Hp' Hh' Hzs' Hin' HdF. open_fw.
  unfold RI. split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]]].
  - unfold zst. split; [exact Hsc'|]. split; [exact Hw'|]. split; [exact Hp'|]. split; [exact Hh'|]. split; [exact Hzs'|exact Hin'].
  - exact (FWSA_agree G m m' Hfs HagG HdF ltac:(lia)).
  - exact (FWL_agree G m m' Hfl HagG HdF ltac:(lia)).
  - intros x Hx. apply Hgr'. exact (M1 x Hx).
  - intros x Hx. apply Hgr'. exact (M2 x Hx).
  - intros x Hx. apply Hgr'. exact (M3 x Hx).
  - intros x Hx. apply Hgr'. exact (M4 x Hx).
  - intros x Hx. apply Hgr'. exact (M5 x Hx).
  - intros x Hx. apply Hgr'. exact (M6 x Hx).
  - intros x Hx. rewrite (HagG x) by (intros HG; exact (Hx (HGLF _ HG))). exact (Hag x Hx).
  - intros x Hx. apply Hgr'. exact (Hgr x Hx).
  - apply (proj1 ROM_local m m' Hrom). intros x Hx. apply HagG. intros HG. exact (HLFimg _ (HGLF _ HG) Hx).
Qed.

Lemma zst_keep_S : forall m m' s G, RI m s -> agree_out G m m' -> disj_franges G S dsl_SIZE ->
  dsl_scalars s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc m' S p s.
Proof.
  intros m m' s G (Hz & _) Hag Hd. open_fw.
  eapply (dsl_scalars_agree s6a_segs _ _ _ G); [exact (proj1 Hz) | exact Hag | exact Hd | lia | unfold dsl_SIZE; lia].
Qed.

Lemma zst_keep_W : forall m m' s G, RI m s -> CSTL s -> agree_out G m m' -> disj_franges G W (2 * ws) ->
  dsl_windowA s6a_segs m' p s.
Proof.
  intros m m' s G (Hz & _) (Hl & _) Hag Hd. open_fw.
  destruct Hz as (_ & Hw & _). unfold dsl_windowA in *. rewrite Hl in Hw |- *.
  eapply (cells_agree_out s6a_segs G); [exact Hag | | cbn; lia | lia | lia | exact Hw].
  replace (1 * (2 * ws)) with (2 * ws) by lia. exact Hd.
Qed.

Lemma zst_keep_PV : forall m m' s G, RI m s -> CSTL s -> agree_out G m m' -> disj_franges G PV (2 * ws) ->
  dsl_prevA s6a_segs m' p s.
Proof.
  intros m m' s G (Hz & _) (_ & Hl & _) Hag Hd. open_fw.
  destruct Hz as (_ & _ & Hpv & _). unfold dsl_prevA in *. rewrite Hl in Hpv |- *.
  eapply (cells_agree_out s6a_segs G); [exact Hag | exact Hd | cbn; lia | lia | lia | exact Hpv].
Qed.

Lemma zst_keep_HD : forall m m' s G, RI m s -> CSTL s -> agree_out G m m' -> disj_franges G HD (2 * hs) ->
  dsl_headA s6a_segs m' p s.
Proof.
  intros m m' s G (Hz & _) (_ & _ & Hl & _) Hag Hd. open_fw.
  destruct Hz as (_ & _ & _ & Hh & _). unfold dsl_headA in *. rewrite Hl in Hh |- *.
  eapply (cells_agree_out s6a_segs G); [exact Hag | exact Hd | cbn; lia | lia | lia | exact Hh].
Qed.

Lemma zst_keep_Z : forall m m' s G, RI m s -> agree_out G m m' -> disj_franges G strm zsl_SIZE ->
  zsl_scalars s6a_segs m' strm zp S (ds_strm s).
Proof.
  intros m m' s G (Hz & _) Hag Hd. open_fw. destruct Hz as (_ & _ & _ & _ & Hzs & _).
  eapply (zsl_scalars_agree s6a_segs G); [exact Hzs | exact Hag | exact Hd | lia | unfold zsl_SIZE; lia].
Qed.

Lemma zst_keep_IN : forall m m' s G, RI m s -> CSTL s -> agree_out G m m' -> disj_franges G INP ILEN ->
  zsl_input s6a_segs m' zp (ds_strm s).
Proof.
  intros m m' s G (Hz & _) (_ & _ & _ & Hinp & _) Hag Hd. open_fw. destruct Hz as (_ & _ & _ & _ & _ & Hin).
  unfold zsl_input in *. rewrite Hinp in Hin |- *.
  eapply (cells_agree_out s6a_segs G); [exact Hag | | cbn; lia | lia | lia | exact Hin].
  replace (1 * ILEN) with ILEN by lia. exact Hd.
Qed.

(** RI across a change inside the window below the frame (a callee's), with the regions apart from it *)
Lemma RI_below : forall m m' s,
  RI m s -> CSTL s -> agree_out [(sp - FW_STK, FW_STK - 288)] m m' -> (forall x, m x <> None -> m' x <> None) ->
  RI m' s.
Proof.
  ltac2:(KReplay.run1z (kr_t_FillWin6aA ()) [] "#$^Sp%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17!s2%8g002;Q10Q11Q!sG'9O1S1:pB1!t7$;Q1;g002]g004CS1<f2f0O2g005ef1O1g007Ig008VS1=g0096g009VS1>Q1>O2S1?g00:4S1@Q!s9$g00:TS1Ap,2spg00;1S1BO2Q1AQ1Bg00<NS1C!uC5<lS1DQ!u?%EO1!s$,S1FO2O4g00=QS1GQ1?O1S1HO3f4f3O3Q!uZ$>1S1Ig00>JS1JQ1:f6f0!u1$>dS1KQ!ui%LO3O1Q1IQ!sI'1O1Q!s<%!v'%i201xpB1120g00?Fg00@SS1MQ!u#4!s%$D!s/-!s%5!sA+!wi&NO1S1O!uP/!s>%P!s93O1S1Q!tA:!sx%PO1S1R!s\5S!tw=!sT6TQ1Bp,3memp,1S!wu$p,1pp,2zpp,2dsp,3HFWO<g00AnS1Ug00BIS1V!s^$2spO2Q1V!xU'BeS1W!tN'!ui&X!s6$!v62!sB&Y!tW,ZO2S1[O2!z3$CBQ1MQ1QQ1SQ!tqMQ1UQ1Vg00DNS1\p,1S!tk$g00DlS1]p,1Sg00EIS1^O2S1_Q!t>+FW!t>Zg00GcS1`Q1\g00H?S1ap,1pO1!tH$Q1]Q!s7'g00IMS1bQ1Xg00IjS1c!ss$O1O2S1dO2S1e!t_,KJ!uw]!tZ%LWS1f!tZ3!s7&Q!t>%g!t>,Mc!t>cO0S1h!t>3!s7&Q!um'P<S1i!um-jO2S1k!tU,Q_!tUcRnS1l!tU3l!wI+T:S1mO2S1n!tC,UH!tCcVUS1o!sI$!tD%`!tD$!s8'g00W`!#5j$Y8g00ZWS!sw$!u{$!u}$qO2!t],\5Q!y1+Q!vL+!s,$g00]R!t{WS1rO4!u$'!~|/7O1S1!tV$S1tO1!tH,!v[&!tW,!#3Z7t!}t'u!s/'vO1!u>&^_!u><Q!t]23!sH/!tH&i!tH2v!vK%!t%$`<!t%C!w_&aXQ!w1-S1w!se$c9!thI\g00dU!sh1x!xN&xQ1WQ!#52%6O1S1yO2S1z!to&f7!toF]Q1wQ!sw%q!s\$gVS1{g00hg!sC$F!s+$C!#7l3!#6Y+|O1S1}!#6B+~!sU$uO1S20O2O2S21!y/:O6S22g00j9S23g00jXS24Q2!wO$!#=Y%Q1\Q1\O4S25g00k7!z6021!z6I26g00lGS27g00m2S28Q23Q!t9&!vi&\!xr'O2S29g00mJS2:g00moS2;Q1>Q28g00nNS2<Q1`g00nnS2=Q23!wi%oPS2!u#&O2S2?!t,'!yq+!sD&!t3,@O<g00ojS2A!x2$ZO2S2B!t['XO2S2C!xp%!sB$!s?'[O2!#Af%2D!s/'E!sN'!s\$Fg010RS2Gg010nS2H!t,%f1O3pB0000i212HapB0121S2IQ2FQ2G!si'!t-+pB1!sF$JQ!to&yO2S2KQ!td,y!td,z!td,L!s/'M!t#&!tO&y!tO,!tI'N!tI1z!tI3Of1Q2>g011Rg0128!uZ'O2Q2CeS2PO1S2QQ2Lf4Q!s3%RQ2DQ1Gg012YS2SO1g013ES2TQ!s3'eS2UQ1>!s3$4CS2V!s3+aS2Wg015ES2X!s;'60S2Yg016OS2ZQ2Zg016oS2[g017OS2\Q1>g018:S2]!xk,^g018]S2_Q!s<&!xc,`O4g019DS2aO7g019dQ!t;&Q2[O2S2bg01:Ff0f2!up%;8S2cg01;XS2dO2Q1JQ!s6$<8f0f!v#$dO3dg01<d!tO%f1O3O4S2ei224__ffpB2122i238__varmap!s8$3i245__wit!s5$4Q29f0i257__arith!s<$5i266__sat6!s6$6i27!s6%4!s6$7i28!s6%3!s6$8!s<'9!s<%5!s6$9!sb%O4Q27Q28!|%+24!s%7!#3]$2fO1S2gO1S2hO1S2iO1S2jO1S2k!z4&!#7Y&CQ1YO1S2lO2S2mQ2:Q!}f'Q!}a$Q2=!}C5@Q2kQ2l!}L&!sb%nO<Q2BQ2EQ2IQ2JQ2KQ2MQ2NQ2OQ!y|$Q!yu'!yc$Q!yk&Q!yf&Q!ya&Q2W!xB,YQ!yM$Q2[Q!yC$Q2`Q!y-+!tE%oO4Q2aO7Q2bQ2e!wt%!wh%!w_'mf0!wT%!vf%!w&%!w6/!w+3!w%+g01=CQ1?Q22O2S2pO2e!z5$=cS2qg01?0S2r!sF$3Q22Q25O4S2sQ!s:&!wm'!s?%O2Q1{!s3$3Q2fQ25Q26!x?'3Q2f!}K$!wE:3Q1\Q2?Q2fQ1X!#5a&XO2S2t!w;~!w;,^!w;,!tE%u!w;DC!w;S!v$%fQ!z_+X!xO&v!v3:!v&%t!zH'!z=~!z=-u!v$$!z2Ev!z2VfQ!yx&Q2qQ!y],f!yX8g!yX4g!#<y/!#N^'2wO2S2x!ypCgQ2w!~,'!sX$y!yp~!yp8!tE%z!vyDx!ypYg!yp+2w!yp&{!v3:!v&%y!yp~!yp6z!ypJ{!ypVg!yp9g!yp8h!yp4h!yp04O1S2|O2S2}!ykChQ2|!yk'!sX$~!yk~!yk9|O2S30!vtD}!ykYh!yk,|!yk%31!v3:!v&%~!yk~!yk530!ykI31!ykVh!yk9h!yk8i!yk4i!yk0|O1S32O2S33!ykCiQ32!yk&!sX%4!yk~!yk8!tE%5!vtD3!ykYi!yk+32!yk&6!v3:!v&$34!yk~!yk65!ykJ6!ykVi!yk9i!yk8j!yk4j!yk0NO1S37O2S38!ykCjQ37!yk'!sX$9!yk~!yk9!tE$:!vtD8!ykYj!yk,7!yk&;!v3:!v&$39!yk~!yk6:!ykJ;!ykVj!yk9j!yk,g01?LfHfGfFfFQ1=Q1?!#Y:,!#oh$Q21O2S3<Q1AQ21Q1FO2S3=O4Q1HO3S3>fEfDfC!#R0$A8S3?Q3>f0O2!v[;p-0p-0!t2'>!v^3g01BFS3@!sw%BdS3AQ1>f2O2S3Bf1Q!s5%3O2O4S3CQ!#T7+CBS3D!w17g01CfS3E!sB:DJS3F!wi9!x$>g01DnS3G!s1%EQS3H!uC$3O2S3Ig01F4S3J!yz$!#J^$!vU$KQ!s:0~O2!#=F&0O2O3O3S3LO3S3Mg01FWS3NQ!s}&!#^v%2S3O!yA&S3P!yqBOQ2_!t>&3MQ!ty$Q3LQ3KO3S3QO3S3R!sr&O7g01G>!ss7O5O7Q1KQ2ZO1Q!vb9Q!v]:!toSLO3!t^+Q!wu<GbS3S!sB7f5O6!tpR!tmA!tg%!wF%D!wF+T!#Z<,!#c`-!#xA,S3UO2O3S3VQ3NQ!wx+!v+NV!t3-5O1S3W!y5$!v<B!u]_!uM5!#uC$}!uM/X!uM%Y!uM[Y!t3-OO1S3Z!uM~!uM@!#{C4|!u['[!uh,!s9'\!un%]!un[]Q30!u^0!{#96O6O7!s$+8!#8[:i2:4__x1pB012:i2;4__x2!s4$;i2<4__x3!s4$<i2=4__p!sP%=i2>4__p!sP%>!#7,1g01HFS3^!#mV&Af0!#8G%_f!#ic$f1Q1]Q3_Q3=O2S3`!#mE$1H`S3aO2Q!sa/1!sa&bf2!sa%2!sa$b!s=&cO2!sW$f4!s\-]f3Q3UO2S3d!s\1dQ!{d$2!t20!sT$XO2S3e!sT1eQ!yk$!sT6\O2S3f!sT1fQ2|!sT%f5!s-%O2!#gt/:!s+$;!s+$<!s+$=!s+$>f0!t-/p,!$$I=!yh%S3g!ym02S3hf6!t[%6!t[$h!u17!#|p%!sP-e!sH2f!sH4g!sH2h!sH4k!sH2l!sH4!#yp+!uN'!}g$iO1S3j!w#5!sT42Q3i!u`,k!u`1k!xA-a!w>,O2!vo5!#|[$3l!sg1l!w~+p,1Sf6p,2spf5O6!#AZ,!#AB%i2?!#g{$!#AX$?i2@!s6%!#An$@Q3?!#A/23<Q21O4!s=4!tD$!s=4!t{&3UO2Q3W!sF=XO2Q3Z!sF=\O2!t-8!y-%!s]5!y0&Q1d!sC6f!sC?!$$h'j!sC6!x6'3!sC6!x#%!#D$$!s$7f1O2eQ3?g01I=!s3$i2A2HxpB012A!s+$0fBg01J_!#EK$Q3>fEfCg01LIS3mQ3<Q3=Q1H!xm%^!#HN;1!#Dh6Q3!tv$3Bf!#HS'O4S3n!#HX'!#DM8!#9l:!#9UF!#B2$OQ!#C<$o!s-$Q3NQ3I!#C+'p!soHI!#?<6!#3D$!#3=/S3qO2!t2&!#JS&S3r!#C&Er!tVHoQ3Q!u94s!#:+>!#9|$!#9t$!y='^Q1VQ3cf0O2S3t!#7%%0Q3qO2Q3b!#3B'!s=$1!s=%1Af2!#8m%uO!$-{&3uQ3=O2f!s=$v!#7?6f0!#}X&Sf:O3!~]5!~S%!~I'!tC%_Q3<!t2,<!#:o%wp,1SO2O2eg01M^S3x!zD&O2!#GH%O2!zt/DfCQ!zq-!}G/!zvC!zy6C!zd~!zd%T!zd&y!zd7z!zdIg01P!#Tp$uQ3OO3!sn&y!sn+{!zHF{!t:Hy!zH7|!zHK!#A6$S3}!w9,!z0'Q3u!z#$!z\%~!z\+1bQ1Xf1!z\%u!zc3!sD%!#:C%Af3!zj%40!y^+40!zj,41!#?'<S42!zs&!$05-!#=}&9O4!{&Cx!#8I/2O7O8g01Q?!zZ@f!zZE3}Q!ti8!#?F&8!tiHf!ti5Rj!ti@!#:++!tiJ!$5t+!#@g&7!tiH!#;=,!ti'TU!#9~/!tg1!#@`'m!#9~R!#9iZ!#8{aY!#8v,43!#8v444!}TE44Q!#8>V!#84,43!#847!s=%uO2Q!#7p?!#Eb-!#7uIn!#7u'3w!se+O2O2e!xe$!x5,!#7o'V!|;A!$@K&Q1q!#7p~!#7p1!#7&JQ3O!#6u24!#ZCE45Q!#6=R!#6:/!#6$+f1!#5x6f2O2Q40O2Q!#5T>!xT+q!w,,f5!}uH!w\-!}v%!w{1!#c3%1FO2S46Q1F!#f;H!x/6AQ1>!uZ$!x6+!#<ibI!#_[$47!s-$!x&$M!#VDHRQ3NQ47!#V9+!x'@Q!#;,-1Af0!v,&8!s-$Q3_!|5&`Q48O!#RG$12:!wZ&O1!wK-!#h/AQ3xQ!w'$!wP$Ai2B3AP!x3%Bi2C3AP!tf%Ci2D3AP!ty%Di2E3AP!t5%Ei2F3AP!#iK$Fi2G2AP!s2$GQ1<fAf@O2S49eQ49ei2H4Lil!sQ%Hi2I4Lai!s4%Ii2J4Ln!s4&Ji2K3Lhs!s3$Ki2L3Lw!s3%Li2M3LIN!s3$Mi2N5Lstrm!s5$Ni2O3LHD!s3$Oi2P3LPV!s3$Pi2Q2LW!s2$Qi2R2LS!s2$Ri2S3Ls!$:o$Si2T3Hgr!wH$Ti2U3Hag!s3$Ui2V2HC!s2$Vi2W3HRI!s3$Wi2X1s!s1$Xi2Y2m'!s2$Yi2Z1m!s1$Zo").
Qed.

(** RI across a store into the loop's own slot (BOTH: SP + 72 .. SP + 80) *)
Lemma RI_slot : forall m s (b : Z) bs,
  RI m s -> CSTL s -> sp - 216 <= b -> b + Z.of_nat (length bs) <= sp - 208 ->
  RI (wbytes m (zw b) bs) s.
Proof.
  intros m s b bs HRI HC Hb1 Hb2. open_fw.
  pose proof HRI as (Hz & Hfs & Hfl & M1 & M2 & M3 & M4 & M5 & M6 & Hag & Hgr & Hrom).
  apart 0%nat 1%nat. apart 0%nat 2%nat. apart 0%nat 3%nat. apart 0%nat 4%nat. apart 0%nat 5%nat. apart 0%nat 6%nat.
  assert (HagW : agree_out [(b, Z.of_nat (length bs))] m (wbytes m (zw b) bs)).
  { apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia]. }
  unfold RI. split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]]].
  - destruct Hz as (Hsc & Hw & Hp & Hh & Hzs & Hin). unfold zst.
    split; [exact (zst_keep_S m _ s _ HRI HagW ltac:(apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_nil]))|].
    split; [exact (zst_keep_W m _ s _ HRI HC HagW ltac:(apply disj_franges_cons; [lia | apply disj_franges_nil]))|].
    split; [exact (zst_keep_PV m _ s _ HRI HC HagW ltac:(apply disj_franges_cons; [lia | apply disj_franges_nil]))|].
    split; [exact (zst_keep_HD m _ s _ HRI HC HagW ltac:(apply disj_franges_cons; [lia | apply disj_franges_nil]))|].
    split; [exact (zst_keep_Z m _ s _ HRI HagW ltac:(apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil]))|].
    exact (zst_keep_IN m _ s _ HRI HC HagW ltac:(apply disj_franges_cons; [lia | apply disj_franges_nil])).
  - exact (FWSA_slot m b bs Hfs ltac:(lia) ltac:(lia) ltac:(lia)).
  - exact (FWL_slot m b bs Hfl ltac:(lia) ltac:(lia) ltac:(lia)).
  - apply mapped_wbytes; exact M1.
  - apply mapped_wbytes; exact M2.
  - apply mapped_wbytes; exact M3.
  - apply mapped_wbytes; exact M4.
  - apply mapped_wbytes; exact M5.
  - apply mapped_wbytes; exact M6.
  - eapply agree_out_trans; [exact Hag | eapply agree_out_weaken; [exact HagW |]].
    intros x Hx. cbn in Hx. unfold LF, FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK. cbn [in_franges].
    first [ solve [ clear - Hx Hb1 Hb2; lia ] | lia ].   (*               (2) speed, proof only: lia over the facts it needs (as the ASan port         's RI_slot) *)
  - intros x Hx. apply wbytes_grows. exact (Hgr x Hx).
  - apply (proj1 ROM_local m _ Hrom). intros x Hx. apply HagW. intros HG. cbn in HG.
    apply (HLFimg (bv_unsigned x)); [|exact Hx]. unfold LF, FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK. cbn [in_franges].
    first [ solve [ clear - HG Hb1 Hb2; lia ] | lia ].   (*               (2) speed, proof only: as above *)
Qed.

Lemma RI_updS : forall m s (off : Z) (w : nat) v s',
  RI m s -> CSTL s ->
  dsl_scalars s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc (wbytes m (zw (S + off)) (Z_to_le_bytes w v)) S p s' ->
  ds_window s' = ds_window s -> ds_prev s' = ds_prev s -> ds_head s' = ds_head s -> ds_strm s' = ds_strm s ->
  sub_franges LF (S + off) (Z.of_nat w) -> 0 <= off -> off + Z.of_nat w <= dsl_SIZE ->
  RI (wbytes m (zw (S + off)) (Z_to_le_bytes w v)) s'.
Proof.
  intros m s off w v s' HRI HC Hsc' Ew Ep Eh Est Hsub Ho1 Ho2. open_fw.
  assert (Hag : agree_out [(S + off, Z.of_nat w)] m (wbytes m (zw (S + off)) (Z_to_le_bytes w v))).
  { apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl|].
    apply sub_franges_here; lia. }
  assert (Hgr : forall x, m x <> None -> wbytes m (zw (S + off)) (Z_to_le_bytes w v) x <> None).
  { intros x Hx. apply wbytes_grows. exact Hx. }
  apart 0%nat 1%nat. apart 1%nat 2%nat. apart 1%nat 3%nat. apart 1%nat 4%nat. apart 1%nat 5%nat. apart 1%nat 6%nat.
  eapply (RI_transport m _ s s' [(S + off, Z.of_nat w)] HRI HC Hag); try assumption.
  - intros x Hx. apply Hsub. cbn in Hx. lia.
  - unfold dsl_windowA. rewrite Ew. apply (zst_keep_W m _ s _ HRI HC Hag).
    apply disj_franges_cons; [lia | apply disj_franges_nil].
  - unfold dsl_prevA. rewrite Ep. apply (zst_keep_PV m _ s _ HRI HC Hag).
    apply disj_franges_cons; [lia | apply disj_franges_nil].
  - unfold dsl_headA. rewrite Eh. apply (zst_keep_HD m _ s _ HRI HC Hag).
    apply disj_franges_cons; [lia | apply disj_franges_nil].
  - rewrite Est. apply (zst_keep_Z m _ s _ HRI Hag). apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil].
  - rewrite Est. apply (zst_keep_IN m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply disj_franges_cons; [lia | apply disj_franges_nil].
Qed.

Lemma RI_updZ : forall m s (off : Z) (w : nat) v st',
  RI m s -> CSTL s ->
  zsl_scalars s6a_segs (wbytes m (zw (strm + off)) (Z_to_le_bytes w v)) strm zp S st' ->
  cs_input st' = cs_input (ds_strm s) ->
  sub_franges LF (strm + off) (Z.of_nat w) -> 0 <= off -> off + Z.of_nat w <= zsl_SIZE ->
  RI (wbytes m (zw (strm + off)) (Z_to_le_bytes w v)) (set_strm s st').
Proof.
  intros m s off w v st' HRI HC Hzs' Ein Hsub Ho1 Ho2. open_fw.
  assert (Hag : agree_out [(strm + off, Z.of_nat w)] m (wbytes m (zw (strm + off)) (Z_to_le_bytes w v))).
  { apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl|].
    apply sub_franges_here; lia. }
  assert (Hgr : forall x, m x <> None -> wbytes m (zw (strm + off)) (Z_to_le_bytes w v) x <> None).
  { intros x Hx. apply wbytes_grows. exact Hx. }
  apart 0%nat 5%nat. apart 1%nat 5%nat. apart 2%nat 5%nat. apart 3%nat 5%nat. apart 4%nat 5%nat. apart 5%nat 6%nat.
  eapply (RI_transport m _ s (set_strm s st') [(strm + off, Z.of_nat w)] HRI HC Hag); try assumption.
  - intros x Hx. apply Hsub. cbn in Hx. lia.
  - apply (zst_keep_S m _ s _ HRI Hag). apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_nil].
  - apply (zst_keep_W m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_PV m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_HD m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - unfold zsl_input. cbn [ds_strm set_strm]. rewrite Ein.
    pose proof (zst_keep_IN m _ s _ HRI HC Hag) as K. unfold zsl_input in K. apply K.
    apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply disj_franges_cons; [lia | apply disj_franges_nil].
Qed.

Lemma RI_updW : forall m m' s w' lo hi,
  RI m s -> CSTL s ->
  agree_out [(W + lo, hi - lo)] m m' -> (forall x, m x <> None -> m' x <> None) ->
  0 <= lo -> lo <= hi -> hi <= 2 * ws ->
  arr_len w' = 2 * ws -> cells s6a_segs m' W 1 1 (2 * ws) (arr_get w') ->
  RI m' (set_window s w').
Proof.
  intros m m' s w' lo hi HRI HC Hag Hgr Hlo Hlh Hhi Hlen Hc. open_fw.
  apart 0%nat 2%nat. apart 1%nat 2%nat. apart 2%nat 3%nat. apart 2%nat 4%nat. apart 2%nat 5%nat. apart 2%nat 6%nat.
  eapply (RI_transport m m' s (set_window s w') [(W + lo, hi - lo)] HRI HC Hag); try assumption.
  - intros x Hx. cbn in Hx. unfold LF, FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK. cbn [in_franges]. do 6 right. left. lia.
  - apply (zst_keep_S m _ s _ HRI Hag). apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_nil].
  - unfold dsl_windowA. cbn [ds_window set_window]. rewrite Hlen. exact Hc.
  - apply (zst_keep_PV m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_HD m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_Z m _ s _ HRI Hag). apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil].
  - apply (zst_keep_IN m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply disj_franges_cons; [lia | apply disj_franges_nil].
Qed.

Lemma RI_updHD : forall m m' s h',
  RI m s -> CSTL s ->
  agree_out [(HD, 2 * hs)] m m' -> (forall x, m x <> None -> m' x <> None) ->
  arr_len h' = hs -> cells s6a_segs m' HD 2 2 hs (arr_get h') ->
  RI m' (set_head s h').
Proof.
  intros m m' s h' HRI HC Hag Hgr Hlen Hc. open_fw.
  apart 0%nat 4%nat. apart 1%nat 4%nat. apart 2%nat 4%nat. apart 3%nat 4%nat. apart 4%nat 5%nat. apart 4%nat 6%nat.
  eapply (RI_transport m m' s (set_head s h') [(HD, 2 * hs)] HRI HC Hag); try assumption.
  - intros x Hx. cbn in Hx. unfold LF, FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK. cbn [in_franges]. do 8 right. left. lia.
  - apply (zst_keep_S m _ s _ HRI Hag). apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_nil].
  - apply (zst_keep_W m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_PV m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - unfold dsl_headA. cbn [ds_head set_head]. rewrite Hlen. exact Hc.
  - apply (zst_keep_Z m _ s _ HRI Hag). apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil].
  - apply (zst_keep_IN m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply disj_franges_cons; [lia | apply disj_franges_nil].
Qed.

Lemma RI_updPV : forall m m' s pv',
  RI m s -> CSTL s ->
  agree_out [(PV, 2 * ws)] m m' -> (forall x, m x <> None -> m' x <> None) ->
  arr_len pv' = ws -> cells s6a_segs m' PV 2 2 ws (arr_get pv') ->
  RI m' (set_prev s pv').
Proof.
  intros m m' s pv' HRI HC Hag Hgr Hlen Hc. open_fw.
  apart 0%nat 3%nat. apart 1%nat 3%nat. apart 2%nat 3%nat. apart 3%nat 4%nat. apart 3%nat 5%nat. apart 3%nat 6%nat.
  eapply (RI_transport m m' s (set_prev s pv') [(PV, 2 * ws)] HRI HC Hag); try assumption.
  - intros x Hx. cbn in Hx. unfold LF, FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK. cbn [in_franges]. do 7 right. left. lia.
  - apply (zst_keep_S m _ s _ HRI Hag). apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_nil].
  - apply (zst_keep_W m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - unfold dsl_prevA. cbn [ds_prev set_prev]. rewrite Hlen. exact Hc.
  - apply (zst_keep_HD m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_Z m _ s _ HRI Hag). apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil].
  - apply (zst_keep_IN m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply disj_franges_cons; [lia | apply disj_franges_nil].
Qed.

(** FWX across a store outside its three slots *)
Lemma FWX_write_other : forall m v (b : Z) bs,
  FWX m v -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 -> (b + Z.of_nat (length bs) <= sp - 216 \/ sp - 208 <= b) ->
  FWX (wbytes m (zw b) bs) v.
Proof.
  intros m v b bs H Hb0 Hb1 Hd. open_fw. eapply (slots_write (fx_list v) (-216) (-208) m b bs H (fx_in v)); lia.
Qed.

(* BOTH: the stops, from the both skeleton (                                     ): the loop head (+0x14c), the
   no-slide branch's target (+0x404), back from __asan_memcpy (+0x200), the slide's two loop heads (+0x2fc, +0x38c)
   and their exits (+0x34c, +0x3dc), back from read_buf (+0x4a8), the insert loop's head (+0x5d8), its join (+0x774),
   the loop's exit (+0x914), the high-water tail's joins (+0x9b8, +0xa34) and back from __asan_memset (+0x9ac,
   +0xa14); the callees __asan_memcpy, __asan_memset and read_buf *)
Definition fwCA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [(0%nat, 256); (1%nat, 65536); (2%nat, 65536); (3%nat, 256)] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x14c)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x200)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x2fc));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x34c)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x38c)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x3dc));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x404)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x4a8)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x5d8));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x774)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x914)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x9ac));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x9b8)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0xa14)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0xa34));
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memcpy; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memset; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_read_buf] [].

(** the band without disjunctions: every region below 2^47, the stack window above the shadow gap *)
Lemma am_bounds :
  0 <= S /\ S + 5968 <= 2 ^ 47 /\ 0 <= W /\ W + 2 * ws <= 2 ^ 47 /\ 0 <= PV /\ PV + 2 * ws <= 2 ^ 47
  /\ 0 <= HD /\ HD + 2 * hs <= 2 ^ 47 /\ 0 <= strm /\ strm + 112 <= 2 ^ 47 /\ INP + ILEN <= 2 ^ 47
  /\ 17592186044416 + 2147450880 + 4464 <= sp /\ sp <= 2 ^ 47.
Proof.
  pose proof HAM as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8). open_fw.
  unfold amem_rng, SHB, HIGHMEM_LO, FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK, dsl_SIZE, zsl_SIZE in *. lia.
Qed.

(** BOTH: the loop head f + 0x14c's live-in registers (b4_livein2 50680277,                                       
    the closure ra s0 s1 s3 s7 s8 s9 s10 s11 and the frame), with the values the prologue gives them. LREGSC: the
    callee-saved ones (and sp), kept across every call; LREGSA adds ra (S + 172: read_buf's call clobbers it, and
    f + 0x4d4 reloads it from its frame slot before the loop test). r5: a4 a6 a7 are NOT live at the head; the
    closure of r2 named them only because the tool takes read_buf's arity as a0 .. a7 (no read of a4 / a6 / a7 after
    f + 0x14c comes before a write), and the loop's back edge does not restore them, so r5 drops them *)
Definition LREGSC (regs : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + -288) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 180)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5932) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 120)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 128) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 112) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 88).

Definition LREGSA (regs : bvmap 5 word) : Prop :=
  LREGSC regs /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 172).

(* r5 (NEW): the pass registers: LREGSA and the three shadow offsets the loop head computes (f + 0x198 `srl s6,s3,0x3`,
   f + 0x1a8 `srl s2,s8,0x3`, f + 0x1ac `srl s4,s10,0x3`: s6 = &insert's, s2 = &ins_h's, s4 = &prev's, without the
   base); all callee-saved, live from there to the loop test (              , the closure at f + 0x404) *)
Definition LREGSP (regs : bvmap 5 word) : Prop :=
  LREGSA regs /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 120) / 2 ^ 3)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 112) / 2 ^ 3)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5932) / 2 ^ 3).

(* the run's values: EVar 32 = S, EVar 33 = sp (the caller's) *)
Definition LPC : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit (-288))); (8, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 3); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 180));
   (19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5932)); (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880); (24, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 120));
   (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 128)); (26, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 112)); (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 88))].
Definition LPA : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  LPC ++ [(1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172))].
(* r5 (NEW): LREGSP's pins *)
Definition LPP : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  LPA ++ [(18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 120)) 3);
          (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 112)) 3);
          (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5932)) 3)].

Lemma LREGSC_via : forall regs R (l : list reg),
  LREGSC regs -> (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r l = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r) ->
  forallb (fun r : reg => negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r l)) [2; 8; 9; 19; 23; 24; 25; 26; 27]%bv = true ->
  LREGSC R.
Proof.
  intros regs R l (A2 & A8 & A9 & A19 & A23 & A24 & A25 & A26 & A27) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X2 & X8 & X9 & X19 & X23 & X24 & X25 & X26 & X27 & _).
  unfold LREGSC. rewrite !Hfr by assumption. repeat split; assumption.
Qed.

Lemma LREGSA_via : forall regs R (l : list reg),
  LREGSA regs -> (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r l = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r) ->
  forallb (fun r : reg => negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r l)) [1; 2; 8; 9; 19; 23; 24; 25; 26; 27]%bv = true ->
  LREGSA R.
Proof.
  intros regs R l (HC & A1) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X1 & X2 & X8 & X9 & X19 & X23 & X24 & X25 & X26 & X27 & _).
  split; [eapply LREGSC_via; [exact HC | exact Hfr | cbn; rewrite X2, X8, X9, X19, X23, X24, X25, X26, X27; reflexivity]|].
  rewrite !Hfr by assumption. exact A1.
Qed.

(* r5 (NEW) *)
Lemma LREGSP_via : forall regs R (l : list reg),
  LREGSP regs -> (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r l = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r) ->
  forallb (fun r : reg => negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r l)) [1; 2; 8; 9; 18; 19; 20; 22; 23; 24; 25; 26; 27]%bv = true ->
  LREGSP R.
Proof.
  intros regs R l (HA & A18 & A20 & A22) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X1 & X2 & X8 & X9 & X18 & X19 & X20 & X22 & X23 & X24 & X25 & X26 & X27 & _).
  split; [eapply LREGSA_via; [exact HA | exact Hfr | cbn; rewrite X1, X2, X8, X9, X19, X23, X24, X25, X26, X27; reflexivity]|].
  rewrite !Hfr by assumption. repeat split; assumption.
Qed.

(** the model side of the slide and of the field stores (U's, D6U/FillWin6uA) *)
Definition slide_fields (s1 : deflate_state) : deflate_state :=
  let s2 := set_match_start s1 (wrap32 (ds_match_start s1 - ws)) in
  let s3 := set_strstart s2 (ds_strstart s1 - ws) in
  let s4 := set_block_start s3 (ds_block_start s1 - ws) in
  if ds_strstart s1 - ws <? ds_insert s1 then set_insert s4 (ds_strstart s1 - ws) else s4.

Local Ltac in_LF := unfold LF, FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK; repeat first [ apply sub_franges_here; cbn; lia | apply sub_franges_later ].

Local Ltac ri_field upd :=
  intros m s v HRI HK; pose proof HRI as (Hz & _); open_fw;
  eapply RI_updS; [ exact HRI | exact HK
    | apply upd; [exact (proj1 Hz) | lia | unfold dsl_SIZE; lia]
    | reflexivity | reflexivity | reflexivity | reflexivity
    | in_LF | lia | unfold dsl_SIZE; cbn; lia ].

Lemma RI_match_start : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 176)) (Z_to_le_bytes 4 v)) (set_match_start s v).
Proof. ri_field (dsl_upd_match_start s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.
Lemma RI_strstart : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 172)) (Z_to_le_bytes 4 v)) (set_strstart s v).
Proof. ri_field (dsl_upd_strstart s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.
Lemma RI_lookahead : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 180)) (Z_to_le_bytes 4 v)) (set_lookahead s v).
Proof. ri_field (dsl_upd_lookahead s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.
Lemma RI_block_start : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 152)) (Z_to_le_bytes 8 v)) (set_block_start s v).
Proof. ri_field (dsl_upd_block_start s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.
Lemma RI_ins_h : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 v)) (set_ins_h s v).
Proof. ri_field (dsl_upd_ins_h s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.
Lemma RI_insert : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 5932)) (Z_to_le_bytes 4 v)) (set_insert s v).
Proof. ri_field (dsl_upd_insert s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.
Lemma RI_high_water : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 v)) (set_high_water s v).
Proof. ri_field (dsl_upd_high_water s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.
(* zlib 1.4 (mmap-port           ): slide_hash ends with slid = 1 (U's D6U/FillWin6uA.RI_slid) *)
Lemma RI_slid : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 5960)) (Z_to_le_bytes 4 v)) (set_slid s v).
Proof. ri_field (dsl_upd_slid s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Local Ltac cstl := intros; unfold CSTL in *; dsred; assumption.
Lemma CSTL_match_start : forall s v, CSTL s -> CSTL (set_match_start s v). Proof. cstl. Qed.
Lemma CSTL_strstart : forall s v, CSTL s -> CSTL (set_strstart s v). Proof. cstl. Qed.
Lemma CSTL_lookahead : forall s v, CSTL s -> CSTL (set_lookahead s v). Proof. cstl. Qed.
Lemma CSTL_block_start : forall s v, CSTL s -> CSTL (set_block_start s v). Proof. cstl. Qed.
Lemma CSTL_ins_h : forall s v, CSTL s -> CSTL (set_ins_h s v). Proof. cstl. Qed.
Lemma CSTL_insert : forall s v, CSTL s -> CSTL (set_insert s v). Proof. cstl. Qed.
Lemma CSTL_high_water : forall s v, CSTL s -> CSTL (set_high_water s v). Proof. cstl. Qed.
Lemma CSTL_slid : forall s v, CSTL s -> CSTL (set_slid s v). Proof. intros s v H. exact H. Qed.
Lemma CSTL_set_window : forall s w', CSTL s -> arr_len w' = 2 * ws -> CSTL (set_window s w').
Proof. intros s w' HK Hl. unfold CSTL in *. dsred. rewrite Hl. tauto. Qed.
Lemma CSTL_set_head : forall s h', CSTL s -> arr_len h' = hs -> CSTL (set_head s h').
Proof. intros s h' HK Hl. unfold CSTL in *. dsred. rewrite Hl. tauto. Qed.
Lemma CSTL_set_prev : forall s pv', CSTL s -> arr_len pv' = ws -> CSTL (set_prev s pv').
Proof. intros s pv' HK Hl. unfold CSTL in *. dsred. rewrite Hl. tauto. Qed.

(** slide_hash's element value (shm), as the loops compute it *)
Definition shv (m : Z) : Z := if m <? ws then 0 else m - ws.

Lemma shv_shm : forall mv, 0 <= mv < 65536 -> shv mv = shm ws mv.
Proof.
  intros mv Hm. open_fw. pose proof (wf_wsr _ _ _ (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW)) as Lws'.
  unfold shv. rewrite shm_small by lia. destruct (Z.ltb_spec mv ws), (Z.leb_spec ws mv); lia.
Qed.

Lemma shv_range : forall mv, 0 <= mv < 65536 -> 0 <= shv mv < 65536.
Proof. intros mv Hm. open_fw. unfold shv. destruct (Z.ltb_spec mv ws); lia. Qed.

Lemma ret_ok_zw : forall z, 0 <= z < 2 ^ 64 -> z mod 2 = 0 -> ret_ok (zw z).
Proof. intros z Hz H2. apply ret_ok_even. rewrite u_zw_small by lia. exact H2. Qed.

End Walk.
End FXG.
