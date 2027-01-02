(*                          (            ,        row 33): r2 port of         D17b/D6A/FillWin6aA.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FillWin6aA. *)
(*         (ASan deflate side,           ): fill_window on the dsl ASan image (AddrA.f_fill_window, 3024 bytes, a
   320-byte frame), part A, the twin of                 On ASan, read_buf and slide_hash's two loops are inlined into
   fill_window, and every load and store checks its shadow byte first; each check reads 0 here, so the slow paths and
   the reports are never reached.
   - The frame of reference: fw_pre over the 320-byte frame and the 4096-byte window below it that __asan_memcpy /
     __asan_memset use (FW_STK); SHW, the shadow facts the walk reads; FWAM, the regions' LowMem / HighMem band.
   - The frame: FWSA (the 13 saved registers), FWL (the 20 slots the prologue fills and the fast paths read back),
     FWX (the 3 slots each pass of the loop refills). The slots only the slow paths read are not tracked.
   - RI as U's, with FWSA and FWL for U's saved-register frame and the stack entry of LF over FW_STK.
   - the lia and symex-side tactics the walk files share (FillWin6aP, B, C, D, E hold the pieces). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem TreeMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DKBase6a ShadowE1 ShadowSym RtCellsA Callee6a DeflKitA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_FillWin6aA () := KReplay.lz_vm "##o5I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C>!t-T4D17b3DUA3Tr23D6A:FillWin6aA3FXG4Walk2RI!t%{4CSTLC9!t'T2E16MemRel9!s7$_outK!wG;4list02!wg<4prod00I!y?=Z!y]/!sd81C56Stdlib6ZArith6BinInt1Z3subC<!v]p6FW_STK!{@>Z!zsI1!vRB1C!sF15Logic3notI!s?72eq!vG>!{n'2!x^Y!uv'Mem5fp_sp!vsg6Segs6a8s6a_segs!uM83and00!xO<2le!xk=pow!ued4fp_S!x[@!z<>add!tOY8DSLayout8dsl_SIZE!u?hW!vf>t!txcp_window!v,=mulC!#7,q9ds_w_size!{?hPV!u|b6p_prev!t[hHD!t[ehead!w:s<ds_hash!w=i7fp_strm!ube!sl^Z!{''z!|}k5fp_IN!t]b5zp_in!x-f6ZIface7arr_len!y$s8cs_input!t#s7ds!xE%!s~f!wb'!v-$wf_wsr!xThwf!tlwhsr!s}s5wf_ni!wis:cs_next!zgi!u#4a!u#t;cs_avail!u$v8wf_inlen!ypd9apart_get!sqd:fw_regions!#DN;3nat!#Eh=!sE$!#Djd8fp_!uN$C4!#>b%9micromega;ZifyClasses;rew_iff_rev!#G+2Peano2l!siC5mkrelI!uG@!#E,<6of_nat!sF34Znat5Nat2Z6inj_l!#Lf2!#HY+!#DD<>pow_pos_nonneg!#Ft74True!tn>:pow!sf9!uY,:comparison!sp>7!sL%eI!vm5:ZM!vx,!s\$!xb$!#Nk-!#L#70K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool!#TP>!sF$1!t@A=!t@0C!y7<4findC!#RB;length!#=kd!#4Q%!t5'5Lists7ListDef3nth!#Z0z<RI_transpor!#8FY!#Z8%:in_franges!}D@3!sD@2!}DF8!sJF6!sJF5!|/E4!sIE2!|RI3!spE3!u&F!v>G3!#ZL8or!#6F3!s@%5Fals!#b/~LF!t%{:zst_keep_S!z{`Adisj!z}'_cons!su`@!su0nil!uv~!uv&W!yvE5!tT{;!tT+PV!t2~!t2&HD!vl~!vl&Z!u=~!u=&IN".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(* the shadow-byte reads of a run close from the shz0 / stk_shz0 facts on its memory *)
Local Ltac symex_read_hook ::= sh_rd.
Notation zstR := (zst s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc) (only parsing).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition FW_FRAME : Z := 320.
(* the frame and the runtime window below it (Callee6a.AM_STK) *)
Definition FW_STK : Z := 4416.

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
  unfold amem_rng, SHB, HIGHMEM_LO in A1, A2, A3, A4, A5, A6. unfold HIGHMEM_LO, FW_STK in A7.
  unfold SHW. unfold dsl_SIZE, zsl_SIZE, FW_STK in *.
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
  cell s6a_segs m (sp + c) 8 v -> 320 <= sp <= 2 ^ 63 -> length bs = 8%nat ->
  (-320 <=? c) && (c + 8 <=? 0) && (-320 <=? d) && (d + 8 <=? 0) && ((c + 8 <=? d) || (d + 8 <=? c)) = true ->
  cell s6a_segs (wbytes m (zw (sp + d)) bs) (sp + c) 8 v.
Proof.
  intros m sp c d v bs Hc Hsp Hl Hb. rewrite !Bool.andb_true_iff, Bool.orb_true_iff, !Z.leb_le in Hb.
  apply cell_write_other; [exact Hc | lia | cbn; lia | lia | rewrite Hl; cbn; lia | rewrite Hl; cbn; lia].
Qed.

Lemma cell_ws_sp : forall (m : word -> option byte) (sp c : Z) v,
  320 <= sp <= 2 ^ 63 -> (-320 <=? c) && (c + 8 <=? 0) = true ->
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.
Variable ROM : (word -> option byte) -> Prop.
Hypothesis Hret : ret_ok ra.
Hypothesis HFW : fw_pre s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc FW_STK mem S sp p zp ds.
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6a ROM.
Hypothesis HUB : FillWin6uA.ub_pre S p zp.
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
Local Abbreviation SP := (sp - 320).

(* the bytes the walk may change: U's list, with the stack entry over FW_STK.  zlib 1.4 (mmap-port           , on
               's        of       ): (S + 5952, 12) = high_water (8 bytes) and slid (4 bytes at 5960, set to 1 by
   slide_hash's `sw a1,0(a0)` at [a1115] = f + 0x38c); was (S + 5952, 8). U's D6U/FillWin6uA.LF has the same form *)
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
  320 <= sp <= 2 ^ 63 -> -320 <= lo -> hi <= 0 -> slots m' l.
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
  320 <= sp <= 2 ^ 63 -> -320 <= lo -> hi <= 0 -> slots (wbytes m (zw b) bs) l.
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

(** the slots the prologue fills and the fast paths read back (SP + 24 .. SP + 176 and SP + 208; shadow addresses as
    the code forms them).  zlib 1.4 (mmap-port           , from the driver's 1.4 ASan image, fill_window [a1115]): the
    prologue also spills slid's address (S + 5960) at SP + 48 ([a1115]), and S + 180 / S + 140 / S + 144 sit one slot
    lower than at 1.3.1 (SP + 24 / 32 / 40: [a1115], [a1115], [a1115]); the rest is unchanged *)
Definition fl_list1 : list (Z * Z) :=
  [(-296, S + 180); (-288, S + 140); (-280, S + 144); (-272, S + 5960); (-264, S + 132); (-256, S + 152); (-248, S + 176);
   (-240, S); (-232, S + 80); (-224, (S + 96) / 2 ^ 3 + 2147450880); (-216, ws + -262); (-208, ws);
   (-200, (S + 104) / 2 ^ 3 + 2147450880); (-192, S + 104); (-184, (S + 80) / 2 ^ 3 + 2147450880);
   (-176, (S + 180) / 2 ^ 3 + 2147450880); (-168, S + 112); (-160, S + 120); (-152, S / 2 ^ 3 + 2147450880);
   (-144, S + 96)].
Definition fl_list2 : list (Z * Z) := [(-112, (S + 172) / 2 ^ 3 + 2147450880)].
Definition FWL (m : word -> option byte) : Prop := slots m fl_list1 /\ slots m fl_list2.

(** the slots each pass of the loop writes before it reads them (SP + 184 .. SP + 200; shadow offsets without the
    base) *)
Definition fx_list : list (Z * Z) :=
  [(-136, (S + 5932) / 2 ^ 3); (-128, (S + 112) / 2 ^ 3); (-120, (S + 120) / 2 ^ 3)].
Definition FWX (m : word -> option byte) : Prop := slots m fx_list.

Lemma fs_in : slots_in fs_list (-104) 0 = true. Proof. reflexivity. Qed.
Lemma fl_in1 : slots_in fl_list1 (-296) (-136) = true. Proof. reflexivity. Qed.
Lemma fl_in2 : slots_in fl_list2 (-112) (-104) = true. Proof. reflexivity. Qed.
Lemma fx_in : slots_in fx_list (-136) (-112) = true. Proof. reflexivity. Qed.

(** the whole frame across a change outside it, and the loop slots' stores *)
Lemma FWSA_agree : forall F m m', FWSA m -> agree_out F m m' -> disj_franges F (sp - 320) 320 -> 4416 <= sp <= 2 ^ 63 ->
  FWSA m'.
Proof.
  intros F m m' H Hag Hd Hsp. eapply (slots_agree fs_list (-104) 0 F m m' H fs_in Hag); [|lia|lia|lia].
  intros x Hx. apply Hd. lia.
Qed.

Lemma FWL_agree : forall F m m', FWL m -> agree_out F m m' -> disj_franges F (sp - 320) 320 -> 4416 <= sp <= 2 ^ 63 ->
  FWL m'.
Proof.
  intros F m m' [H1 H2] Hag Hd Hsp. split.
  - eapply (slots_agree fl_list1 (-296) (-136) F m m' H1 fl_in1 Hag); [|lia|lia|lia]. intros x Hx. apply Hd. lia.
  - eapply (slots_agree fl_list2 (-112) (-104) F m m' H2 fl_in2 Hag); [|lia|lia|lia]. intros x Hx. apply Hd. lia.
Qed.

Lemma FWX_agree : forall F m m', FWX m -> agree_out F m m' -> disj_franges F (sp - 320) 320 -> 4416 <= sp <= 2 ^ 63 ->
  FWX m'.
Proof.
  intros F m m' H Hag Hd Hsp. eapply (slots_agree fx_list (-136) (-112) F m m' H fx_in Hag); [|lia|lia|lia].
  intros x Hx. apply Hd. lia.
Qed.

Lemma FWSA_slot : forall m (b : Z) bs, FWSA m -> sp - 136 <= b -> b + Z.of_nat (length bs) <= sp - 112 ->
  4416 <= sp <= 2 ^ 63 -> FWSA (wbytes m (zw b) bs).
Proof. intros m b bs H Hb1 Hb2 Hsp. eapply (slots_write fs_list (-104) 0 m b bs H fs_in); lia. Qed.

Lemma FWL_slot : forall m (b : Z) bs, FWL m -> sp - 136 <= b -> b + Z.of_nat (length bs) <= sp - 112 ->
  4416 <= sp <= 2 ^ 63 -> FWL (wbytes m (zw b) bs).
Proof.
  intros m b bs [H1 H2] Hb1 Hb2 Hsp. split.
  - eapply (slots_write fl_list1 (-296) (-136) m b bs H1 fl_in1); lia.
  - eapply (slots_write fl_list2 (-112) (-104) m b bs H2 fl_in2); lia.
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

Local Ltac open_fw := open_fwpre HFW; unfold FW_STK in *.
Local Ltac apart i j := apart_of HFW i j.

(** every byte LF holds is in LowMem / HighMem, and so is every region *)
Lemma LF_band : forall x, in_franges LF x -> x < SHB \/ HIGHMEM_LO <= x.
Proof.
  intros x Hx. pose proof HAM as (A1 & A2 & A3 & A4 & A5 & _ & A7 & A8).
  unfold LF in Hx. cbn [in_franges] in Hx. unfold amem_rng, SHB, HIGHMEM_LO, FW_STK, dsl_SIZE, zsl_SIZE in *. lia.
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
  dsl_scalars s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc m' S p s' ->
  dsl_windowA s6a_segs m' p s' -> dsl_prevA s6a_segs m' p s' -> dsl_headA s6a_segs m' p s' ->
  zsl_scalars s6a_segs m' strm zp S (ds_strm s') -> zsl_input s6a_segs m' zp (ds_strm s') ->
  disj_franges G SP 320 ->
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
  dsl_scalars s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc m' S p s.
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
  RI m s -> CSTL s -> agree_out [(sp - FW_STK, FW_STK - 320)] m m' -> (forall x, m x <> None -> m' x <> None) ->
  RI m' s.
Proof.
  ltac2:(KReplay.run1z (kr_t_FillWin6aA ()) [] "#$^7p%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17!s2%8g002;Q10Q11Q!sG'9O1S1:pB1!t7$;Q1;g002]g004=S1<f2f0O2g005Xf1O1g0075g008<S1=g008\g009<S1>Q1>O2S1?g009ZS1@Q!s9$g00::S1Ap,2spg00:WS1BO2Q1AQ1Bg00;mS1CQ!uF7<KS1D!s4$!uL&EO1S1FO1!s$,S1GO2O4g00=0S1HQ1?O1S1IO3f4f3O3Q!ug$=PS1Jg00=iS1KQ1:f6f0!u>$>CS1LQ!uv%MO3O1Q1JQ!sI'1O1Q!s<%!v8%i201xpB1120g00>eg00?lS1NQ!u46D!s+1!s//!s5+!s8%!uP&OO1S1P!uP/O1S1Q!s,%R!s>1O1S1S!tD:DQ!sT7T!tr=!s/%Q!sZ3!s^%UQ1Bp,3memp,1S!x/$p,1pp,2zpp,2dsp,3HFWO<g00A@S1Vg00A[S1W!s^$2spO2Q1W!xg'B7S1X!tX'!un&Y!s6$D!s%1!sB&Z!tW,[O2S1\O2!zE$BTQ1NQ1SQ1TQ!tqMQ1VQ1Wg00CZS1]p,1S!tk$g00D8S1^p,1Sg00DUS1_O2S1`Q!t>+E]!t>Zg00FcS1aQ1]g00G?S1bp,1pO1!tH$Q1^Q!s7'g00HGS1cQ1Yg00HdS1d!ss$O1O2S1eO2S1f!t_,J>!uw]!tZ%KES1g!tZ3!s7&Q!t>%h!t>,LK!t>cMRS1i!t>3!s7&Q!um'NXS1j!um-kO2S1l!tU,P5!tUcQ>S1m!tU3m!wI+RDS1nO2S1o!tC,SL!tCcTSS!sI&!tD%a!tD$!s8'g00UX!#5|$Vjg00XCS1q!u{'!u}$rO2!t],Y[Q!y1+Q!vL+!s,$g00[2!t{WS1sO4!u$'!#3--7O1S1t!}8%uO1!tH,!v[&!tW,!#7f5Q1u!#3S0vO1!u;&\9!u;<Q!tZ23!sH/!tE&j!tE2v!vH%!t%$]P!t%C!w\&^fQ!w--S1w!se$`A!thI]g00aW!sh1x!xK&xQ1XQ!#5/%6O1S1yO2S1z!to&c3!toF^Q1wQ!sw%r!s\$dLS1{g00eW!w2:!#9X'5O!#7p7|!xr:O6S1}g00fcS1~g00gBS20Q1~O1Q!#=V&Q1]Q1]O4S21g00ga!yy1|!yyI22g00hkS23g00iVS24Q1~Q!t9&!vW&]!x`'O2S25g00inS26g00jSS27Q1>Q24g00k2S28Q1ag00kRS29Q1~!wW%l4S2:!u#%O2S2;!t,'!y_+!sD&!t3,<O<g00lNS2=!wx$[O2S2>!t['YO2S2?!x^%!sB$!s?'\O2!#Ac%2@!s/'A!sN'!s\$Bg00m6S2Cg00mRS2D!t,%f1O3pB0000i212HapB0121S2EQ2BQ2C!si'!t-+pB1!sF$FQ!to&yO2S2GQ!td,y!td,z!td,H!s/'I!t#&!tO&y!tO,!tI'J!tI1z!tI3Kf1Q2:g00n6g00n\!uZ'O2Q2?eS2LO1S2MQ2Hf4Q!s3%NQ2@Q1Hg00o=S2OO1g00oiS2PQ!s3%10IS2QQ1>!s3%gS2R!s3'1ES2Sg011iS2T!s;'2TS2Ug0133S2VQ2Vg013SS2Wg0143S2!#6;$14^S2Y!xk,Zg015AS2[Q!s<&!xc,\O4g015hS2]O7g016HQ!t;&Q2WO2S2^g016jf0f2!up$17\S2_g018<S2`O2Q1KQ!s6%\f0f!v#$`O3dg019H!tO%f1O3O4S2ai224__ffpB2122i238__varmap!s8$3i245__wit!s5$4Q25f0i257__arith!s<$5i266__sat6!s6$6i27!s6%4!s6$7i28!s6%3!s6$8!s<'9!s<%5!s6$9!sb%O4Q23Q24!|%+20!s%6!}J$1S2bO1S2cO1S2dO1S2eO1S2fO1S2g!z4&!#7G&CQ1ZO1S2hO2S2iQ26Q!}f'Q!}a$Q29!}C5<Q2gQ2h!}L&!sb%jO<Q2>Q2AQ2EQ2FQ2GQ2IQ2JQ2KQ!y|$Q!yu'!yc$Q!yk&Q!yf&Q!ya&Q2S!xB,UQ!yM$Q2WQ!yC$Q2\Q!y-+!tE%kO4Q2]O7Q2^Q2a!wt%!wh%!w_'if0!wT%!vf%!w&%!w6/!w+3!w%+g019gQ1?Q1}O2S2lO2e!z5$:GS2mg01;NS2n!sF$~Q1}Q21O4S2oQ!s:%!vS+!s?%O2Q1{Q1}Q1~Q2bQ21Q22!x?&!s8$!}K$!wE91~Q1]Q2;Q2bQ1Y!#5a&YO2S2p!w;~!w;,Z!w;,!tE%q!w;D?!w;S!{A%bQ!z_+Y!xO&r!zR:!v&%p!zH'!z=~!z=-q!v$$!z2Er!z2VbQ!yx&Q2mQ!y],b!yX8c!yX4c!#<y/!#NI'2sO2S2t!ypCcQ2s!~,'!sX$u!yp~!yp8!tE%v!vyDt!ypYc!yp+2s!yp&w!yp:!v&%u!yp~!yp6v!ypJw!ypVc!yp9c!yp8d!yp4d!yp04O1S2xO2S2y!ykCdQ2x!yk'!sX$z!yk~!yk9!tE${!vtDy!ykYd!yk,x!yk&|!yk:!v&%z!yk~!yk6{!ykJ|!ykVd!yk9d!yk8e!yk4e!yk0EO1S2}O2S2~!ykCeQ2}!yk'}O2S30!yk~!yk9!tE$1!vtD~!ykYe!yk,}!yk%32!yk:!v&$30!yk~!yk531!ykI32!ykVe!yk9e!yk8f!yk4f!yk0OO1S33O2S34!ykCfQ33!yk&!sX%5!yk~!yk8!tE%6!vtD4!ykYf!yk+33!yk&7!yk:!v&$35!yk~!yk66!ykJ7!ykVf!yk9f!yk,g01;jfHfGfFfFQ1=Q1?!#Y:,!#oe$Q1|O2S38Q1AQ1|Q1GO2S39O4Q1IO3S3:fEfDfC!#R0$=OS3;Q3:f0O2!v[;p-0p-0!t2'>!v^3g01>WS3<!sw%?5S3=Q1>f2O2S3>f1Q!s5%3O2O4S3?Q!#T7+?SS3@!w17g01@7S3A!sB;[S3B!wi9!x$>g01A?S3!un&AbS3D!uC$!{4$E!#JS&!vX$FO3S3Gg01BES3HQ!sO&!#mf%2S3I!xk&S3J!yCBIQ2[g01BlS3K!s7$GQ!tP$Q3F!t@'!wd$LO3S3MO3S3N!t&&O7g01CO!t'7O5O7Q1LQ2VO1Q!vD9Q!v?:!u#HQ!tz,FO3!t^+Q!wW<D3S3!tx8f5O6!tpR!tmA!tg%!wV%D!wV+P!#Yv,!#c3-DQ14!#c$/3QO2O3S3RQ3HQ!x5+!v1NR!t8-5O1S3SO2!vAE!ub_!uR5!uO%!#z?,S3T!uM%U!uM[U!t3-PO1S3V!uM~!uM@!#y%1DQ1E!u['WO!#h?23X!un%Y!un[YQ2{!u^0!{+96O6O7!s$+8!#8B:i2:4__x1pB012:i2;4__x2!s4$;i2<4__x3!s4$<i2=4__p!sP%=i2>4__p!sP%>!#6l1g01DWS3Z!#m'&Af0!#4T%[f!#iJ$f1Q1^Q3[Q39O2S3!#q{%1E1S3]O2Q!sa/1!sa&^f2!sa%2!sa$^!s=&_O2!sW$f4!s\-^f3Q3QO2S3`!s\1`Q!{d$2!t20!sT$TO2S3a!sT1aQ!yk$!sT6XO2S3b!sT1bQ2x!sT%f5!s-%O2!#g[/:!s+$;!s+$<!s+$=!s+$>f0!t-/p,!$$S8!yt$!yh%S3c!ym02S3df6!t[%6!t[$d!u17!#|B%!sP-f!sH2g!sH4h!sH2i!sH4l!sH2m!sH4!#yB+!uN'!}g$eO1S3f!w#5!sT42Q3e!u`,g!u`1g!xA-]!w>,O2!vo5t!sg%h!sg1h!w~+p,1Sf6p,2spf5O6!#AA,!#A%%i2?!#gb$!#A?$?i2@!s6%!#AU$@Q3;!#@n238Q1|O4!s=4!tD$!s=4!t{&3QO2Q3S!sF=TO2Q3V!sF=XO2!t-8!y-%!s]5!y0&Q1e!sC6g!sC?!$$:'k!sC6!x6'3f!tY6g!uX&IO3!s$7f1O2eQ3;g01EN!s3$i2A2HxpB012A!s+$0fBg01Fi!#E2$Q3:fEfCg01HLS3iQ38Q39Q1I!xm%_!#H5;1!#DO6Q3<!ts$>f!#H:'O4S3j!#H?'!#D48!#9l:!#9UF!#BB$IQ!#CQ$k!s-$Q3HQ3E!#CA'l!soHE!#?A6!#3D$!#3=/S3mO2!t2&!#J:&S3n!#C/En!tVHkQ3M!u94o!#:+>!#9|$!#9t$!y='ZQ1WQ3_f0O2S3p!#7%%0Q3mO2Q3^!#3B'!s=$1!s=%1Af2!#8m%qO!$-M&3qQ39O2f!~a$r!#7?6f0!#}?&Sf:O3!~]5!~S%!~I'!tC%`Q38!t2,8!#:o%sp,1SO2O2eg01I[S3t!zD&O2!#GM%J!zt0DfCQ!zq-!}G/!zvC!zy6?!zd~!zd%P!zd&u!zd7v!zdIg01LLQ1>Q2qQ3!~c$!sn$u!sn+w!zHFw!t:Hu!zH7x!zHK!#A6$S3y!w9,!z0'Q3q!z#$!z\%z!z\+1cQ1Yf1!z\%q!zc3!sD%!#:C%Af3!zj&{!y^,{!zj-|!#?'<S3}!zs&!$/b-!#=}&9O4!{&Ct!#8I/2O7O8g01Lo!zZ@g!zZE3yQ!ti8!#?F&8!tiHg!ti5NS!ti@!#:++!tiJ!$5I+!#@g&7!tiH!#;=,!ti'P7!#9~/!tg1!#@`'n!#9~R!#9iZ!#8{aZ!#8v-~!#8v440!}TE40Q!#8>V!#84-~!#848~!|f&Q!#7p?!#Eb-!#7uIo!#7u'3s!se+O2O2e!xe$!x5,!#7o'QZ!zP@!$?u&Q1r!#7p~!#7p1!#7&JQ3I!#6u241!xGF1Q!#6=R!#6:/!#6$+f1!#5x6f!s5${O2Q!#5T>!xT+r!w,,f5!}uH!w\-!}v%!w{1!#br&GO2S42Q1G!#ezH!x/6=Q1>!uZ$!x6+!#<ibEQ3LO3S43!s-$!x&$G!#VDHNQ3HQ4!#V9,!x'@Q!#;,-!#Tq$!v,$4!s-$Q3[!|5&\Q44O!#RG$12:!wZ&O1!wK-!#gnAQ3tQ!w'$!wP$Ai2B3AP!x3%Bi2C3AP!tf%Ci2D3AP!ty%Di2E3AP!t5%Ei2F3AP!#i2$Fi2G2AP!s2$GQ1<fAf@O2S45eQ45ei2H4Lil!sQ%Hi2I4Lai!s4%Ii2J4Ln!s4&Ji2K3Lhs!s3$Ki2L3Lw!s3%Li2M3LIN!s3$Mi2N5Lstrm!s5$Ni2O3LHD!s3$Oi2P3LPV!s3$Pi2Q2LW!s2$Qi2R2LS!s2$Ri2S3Ls!$:V$Si2T3Hgr!wH$Ti2U3Hag!s3$Ui2V2HC!s2$Vi2W3HRI!s3$Wi2X1s!s1$Xi2Y2m'!s2$Yi2Z1m!s1$Zo").
Qed.

(** RI across a store into the loop's own slots (SP + 184 .. SP + 208) *)
Lemma RI_slot : forall m s (b : Z) bs,
  RI m s -> CSTL s -> sp - 136 <= b -> b + Z.of_nat (length bs) <= sp - 112 ->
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
    intros x Hx. cbn in Hx. unfold LF, FW_STK. cbn [in_franges].
    clear - Hx Hb1 Hb2. lia.   (*                   (2): lia over the facts it needs only (store in [sp-136, sp-112)) *)
  - intros x Hx. apply wbytes_grows. exact (Hgr x Hx).
  - apply (proj1 ROM_local m _ Hrom). intros x Hx. apply HagW. intros HG. cbn in HG.
    apply (HLFimg (bv_unsigned x)); [|exact Hx]. unfold LF, FW_STK. cbn [in_franges].
    clear - HG Hb1 Hb2. lia.   (*                   (2): lia over the facts it needs only *)
Qed.

Lemma RI_updS : forall m s (off : Z) (w : nat) v s',
  RI m s -> CSTL s ->
  dsl_scalars s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc (wbytes m (zw (S + off)) (Z_to_le_bytes w v)) S p s' ->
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
  - intros x Hx. cbn in Hx. unfold LF, FW_STK. cbn [in_franges]. do 6 right. left. lia.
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
  - intros x Hx. cbn in Hx. unfold LF, FW_STK. cbn [in_franges]. do 8 right. left. lia.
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
  - intros x Hx. cbn in Hx. unfold LF, FW_STK. cbn [in_franges]. do 7 right. left. lia.
  - apply (zst_keep_S m _ s _ HRI Hag). apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_nil].
  - apply (zst_keep_W m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - unfold dsl_prevA. cbn [ds_prev set_prev]. rewrite Hlen. exact Hc.
  - apply (zst_keep_HD m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_Z m _ s _ HRI Hag). apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil].
  - apply (zst_keep_IN m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply disj_franges_cons; [lia | apply disj_franges_nil].
Qed.

(** FWX across a store outside its three slots *)
Lemma FWX_write_other : forall m (b : Z) bs,
  FWX m -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 -> (b + Z.of_nat (length bs) <= sp - 136 \/ sp - 112 <= b) ->
  FWX (wbytes m (zw b) bs).
Proof.
  intros m b bs H Hb0 Hb1 Hd. open_fw. eapply (slots_write fx_list (-136) (-112) m b bs H fx_in); lia.
Qed.

(* the stops: the loop head, the pieces' joins, the callees *)
Definition fwCA : cfg :=
  CFG [(0%nat, 256); (1%nat, 65536); (2%nat, 65536); (3%nat, 256)] [] [EVar 1%nat]
      [(addr! (AddrA.f_fill_window + 0x14c)); (addr! (AddrA.f_fill_window + 0x1e0)); (addr! (AddrA.f_fill_window + 0x2b4));
       (addr! (AddrA.f_fill_window + 0x300)); (addr! (AddrA.f_fill_window + 0x328)); (addr! (AddrA.f_fill_window + 0x374));
       (addr! (AddrA.f_fill_window + 0x390));
       (addr! (AddrA.f_fill_window + 0x394)); (addr! (AddrA.f_fill_window + 0x440)); (addr! (AddrA.f_fill_window + 0x4ac));
       (addr! (AddrA.f_fill_window + 0x4dc)); (addr! (AddrA.f_fill_window + 0x4f8)); (addr! (AddrA.f_fill_window + 0x538));
       (addr! (AddrA.f_fill_window + 0x644)); (addr! (AddrA.f_fill_window + 0x77c)); (addr! (AddrA.f_fill_window + 0x920));
       (addr! (AddrA.f_fill_window + 0x9a8)); (addr! (AddrA.f_fill_window + 0x9f8)); (addr! (AddrA.f_fill_window + 0xa18));
       AddrA.f___asan_memcpy; AddrA.f___asan_memset; AddrA.f_adler32; AddrA.f_crc32] [].

(** the band without disjunctions: every region below 2^47, the stack window above the shadow gap *)
Lemma am_bounds :
  0 <= S /\ S + 5968 <= 2 ^ 47 /\ 0 <= W /\ W + 2 * ws <= 2 ^ 47 /\ 0 <= PV /\ PV + 2 * ws <= 2 ^ 47
  /\ 0 <= HD /\ HD + 2 * hs <= 2 ^ 47 /\ 0 <= strm /\ strm + 112 <= 2 ^ 47 /\ INP + ILEN <= 2 ^ 47
  /\ 17592186044416 + 2147450880 + 4416 <= sp /\ sp <= 2 ^ 47.
Proof.
  pose proof HAM as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8). open_fw.
  unfold amem_rng, SHB, HIGHMEM_LO, FW_STK, dsl_SIZE, zsl_SIZE in *. lia.
Qed.

(** the loop's registers. LREGSC: the callee-saved ones (and sp), kept across every call; LREGSA adds ra (the
    lookahead field's shadow address) and t5 / t6, which the code reloads from the frame after each call *)
Definition LREGSC (regs : bvmap 5 word) : Prop :=
  getr regs 2 = zw (sp + -320) /\ getr regs 9 = zw (S + 180)
  /\ getr regs 18 = zw 2147450880 /\ getr regs 19 = zw (S + 172) /\ getr regs 20 = zw (S + 5932)
  /\ getr regs 21 = zw 2 /\ getr regs 23 = zw (S + 80) /\ getr regs 24 = zw ((S + 96) / 2 ^ 3 + 2147450880)
  /\ getr regs 25 = zw S /\ getr regs 26 = zw (S + 88) /\ getr regs 27 = zw (S + 128).

Definition LREGSA (regs : bvmap 5 word) : Prop :=
  LREGSC regs /\ getr regs 1 = zw ((S + 180) / 2 ^ 3 + 2147450880)
  /\ getr regs 30 = zw (S + 120) /\ getr regs 31 = zw (S + 112).

(* the run's values: EVar 32 = S, EVar 33 = sp (the caller's) *)
Definition LPC : list (Z * expr) :=
  [(2, EAdd (EVar 33) (ELit (-320))); (9, EAdd (EVar 32) (ELit 180));
   (18, ELit 2147450880); (19, EAdd (EVar 32) (ELit 172)); (20, EAdd (EVar 32) (ELit 5932)); (21, ELit 2);
   (23, EAdd (EVar 32) (ELit 80)); (24, EAdd (EShr (EAdd (EVar 32) (ELit 96)) 3) (ELit 2147450880)); (25, EVar 32);
   (26, EAdd (EVar 32) (ELit 88)); (27, EAdd (EVar 32) (ELit 128))].
Definition LPA : list (Z * expr) :=
  LPC ++ [(1, EAdd (EShr (EAdd (EVar 32) (ELit 180)) 3) (ELit 2147450880)); (30, EAdd (EVar 32) (ELit 120));
          (31, EAdd (EVar 32) (ELit 112))].

Lemma LREGSC_via : forall regs R (l : list reg),
  LREGSC regs -> (forall r : reg, reg_in r l = false -> getr R r = getr regs r) ->
  forallb (fun r : reg => negb (reg_in r l)) [2; 9; 18; 19; 20; 21; 23; 24; 25; 26; 27]%bv = true ->
  LREGSC R.
Proof.
  intros regs R l (A2 & A9 & A18 & A19 & A20 & A21 & A23 & A24 & A25 & A26 & A27) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X2 & X9 & X18 & X19 & X20 & X21 & X23 & X24 & X25 & X26 & X27 & _).
  unfold LREGSC. rewrite !Hfr by assumption. repeat split; assumption.
Qed.

Lemma LREGSA_via : forall regs R (l : list reg),
  LREGSA regs -> (forall r : reg, reg_in r l = false -> getr R r = getr regs r) ->
  forallb (fun r : reg => negb (reg_in r l)) [1; 2; 9; 18; 19; 20; 21; 23; 24; 25; 26; 27; 30; 31]%bv = true ->
  LREGSA R.
Proof.
  intros regs R l (HC & A1 & A30 & A31) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X1 & X2 & X9 & X18 & X19 & X20 & X21 & X23 & X24 & X25 & X26 & X27 & X30 & X31 & _).
  split; [eapply LREGSC_via; [exact HC | exact Hfr | cbn; rewrite X2, X9, X18, X19, X20, X21, X23, X24, X25, X26, X27; reflexivity]|].
  rewrite !Hfr by assumption. repeat split; assumption.
Qed.

(** the model side of the slide and of the field stores (U's, D6U/FillWin6uA) *)
Definition slide_fields (s1 : deflate_state) : deflate_state :=
  let s2 := set_match_start s1 (wrap32 (ds_match_start s1 - ws)) in
  let s3 := set_strstart s2 (ds_strstart s1 - ws) in
  let s4 := set_block_start s3 (ds_block_start s1 - ws) in
  if ds_strstart s1 - ws <? ds_insert s1 then set_insert s4 (ds_strstart s1 - ws) else s4.

Local Ltac in_LF := unfold LF, FW_STK; repeat first [ apply sub_franges_here; cbn; lia | apply sub_franges_later ].

Local Ltac ri_field upd :=
  intros m s v HRI HK; pose proof HRI as (Hz & _); open_fw;
  eapply RI_updS; [ exact HRI | exact HK
    | apply upd; [exact (proj1 Hz) | lia | unfold dsl_SIZE; lia]
    | reflexivity | reflexivity | reflexivity | reflexivity
    | in_LF | lia | unfold dsl_SIZE; cbn; lia ].

Lemma RI_match_start : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 176)) (Z_to_le_bytes 4 v)) (set_match_start s v).
Proof. ri_field (dsl_upd_match_start s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.
Lemma RI_strstart : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 172)) (Z_to_le_bytes 4 v)) (set_strstart s v).
Proof. ri_field (dsl_upd_strstart s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.
Lemma RI_lookahead : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 180)) (Z_to_le_bytes 4 v)) (set_lookahead s v).
Proof. ri_field (dsl_upd_lookahead s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.
Lemma RI_block_start : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 152)) (Z_to_le_bytes 8 v)) (set_block_start s v).
Proof. ri_field (dsl_upd_block_start s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.
Lemma RI_ins_h : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 v)) (set_ins_h s v).
Proof. ri_field (dsl_upd_ins_h s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.
Lemma RI_insert : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 5932)) (Z_to_le_bytes 4 v)) (set_insert s v).
Proof. ri_field (dsl_upd_insert s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.
Lemma RI_high_water : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 v)) (set_high_water s v).
Proof. ri_field (dsl_upd_high_water s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.
(* zlib 1.4 (mmap-port           ): slide_hash ends with slid = 1 (U's D6U/FillWin6uA.RI_slid) *)
Lemma RI_slid : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 5960)) (Z_to_le_bytes 4 v)) (set_slid s v).
Proof. ri_field (dsl_upd_slid s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.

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
