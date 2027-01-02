(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(*                    (ASan deflate kit): the ASan half of the deflate walks' kit, beside the converted DeflKit6a.
   AF6a is what the ASan code needs on the current memory, besides U's DI: the runtime cells (RtCellsA.rt_cellsA: the
   shadow base, the use-after-return flag, the cells __asan_memcpy / __asan_memset read), the zero shadow of the
   state, the window, prev, head, the pending buffer and the z_stream, the shadow of the output and input buffers (a
   partial last granule allowed), the zero shadow of the free stack window below the walked function's entry sp and
   of the crc tables, and (r2, for Callee6a r3) a 64-aligned window with writable shadow around each region whose
   slices are handed to __asan_memcpy / __asan_memset (rwin). DKHA adds AF6a at the start, the alignment and the
   HighMem placement of the stack window, to DeflKit6a.DKH.
   Every region DI lets a walk write (DeflKit6a.GDo) lies in LowMem or HighMem (ZRH6a.zrh_band, DUA/LayoutA), and
   every shadow byte of an address below 2^47 lies between them, so AF6a survives every such change (AF_agree). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface ZChkAdl DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 DeflSlow6_1_free DeflSlow6_4_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Arr Step Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflKitA6a () := KReplay.lz_vm "##snI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C9!t4Z2E16MemRel7frangesC<!sqZ4D17b4DUAU3Tr23D6A9DeflKit6a2DI!tqf9!s7$_outI!xN=Z!v+h:in_!v/&!xR25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3sub!s_>tC!{E@;bv_unsignedC!th8not!u%82eq!|#/!zo:2!v[_7BitsLib2BR!y]n6Segs6a8s6a_segs!~;>Z!}nI1!{KyFd!xc=mulC!~ix>ds_lit_bufsize!uPyRZ!u3y9ds_window!t-y7ds_prev!t+}head!t+}strm!w@~_!yH$!t-x<ds_hash_!zS|<region_facts!}/=pow!#37?1!sa=add!#5d^8DSLayout8p!{K'!stg6p!{9%!srj!{#$!srg=p_pending_buf!tmk!{h$!sr_Z!sr'zp_out!x\<6of_natC!#;g;length!|<y:cs_out_!#4Y{<cs_avail!uz$!vng5zp_in!t|l6ZIface7arr_len!u|y8cs_input!#4?w5dsh_K!#ESe5cells!#C1;3nat!#@v-!sE71!w_xge!yRi;zsl_scalars!swh9zsl!xHt!yQ$BlkApi6a:zs!|J$A6a!ySx6RZmisc!t&x3CST!x~s3arr!t{x8apart_ijC4!#7P%9micromega;ZifyClasses;rew_iff_rev!#Lw2Peano2lt!siB5mkrelI!|W@!#OJ34Znat5Nat2Z6inj_ltK!#N+:1!}Z<4list01I!tn5:ZM!ty,!t?$!vw$00I!srA0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool!#T{=!sF%1!t@A=!t@0C!y7<4fin!#DP_:FillWinMem5!~;$!}e,5Lists7ListDef3nth!uj=prod!#Zz]3D6S@!#7x,_free:zr_!#Je$!#<]<!tG%1!~D83and01C=!#5^k:!#5^%A6a3FXG<BR!sQ%_fa!#6mx5BRH_d!#4q8or01I!s@;!wPa3DS68ds6_SIZE!#>Ag8zsl!st$!u$85False!#7t?9is_nonneg!#JB;>pow_po!sN'!t884True!#aQ=:pow!sf&!#8mA2K!#8mL2!#4uC5Psatz06!sOK!tLO1!#9s?3!sD@2!#9sE8!sJF5!#7oH3!#8aD!t`G!smF4!sIE3!#V]hd!{`&!u-F6!#Kee<disj!#j<&!u[E5!#DUxRZ!sL%!#GXxGDo".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** r2: a region R of n bytes that __asan_memcpy / __asan_memset may be handed slices of: in LowMem or HighMem with 8
    bytes of slack, inside a 64-aligned window whose shadow is writable (Callee6a r3's asan_win, for every slice) *)
Definition rwin (m : word -> option byte) (R n : Z) : Prop :=
  amem_rng R (n + 8) /\
  exists RLO RHI, RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ 0 <= RLO <= R /\ R + n <= RHI <= 2 ^ 47 /\ RLO < RHI
                  /\ shw s6a_segs m RLO (RHI - RLO).

Definition AF6a (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (sp K FR : Z) (m : word -> option byte) : Prop :=
  rt_cellsA m
  /\ shz0 s6a_segs m S ds6_SIZE
  /\ shz0 s6a_segs m (p_window p) (2 * ds_w_size ds) /\ shz0 s6a_segs m (p_prev p) (2 * ds_w_size ds)
  /\ shz0 s6a_segs m (p_head p) (2 * ds_hash_size ds) /\ shz0 s6a_segs m (p_pending_buf p) (ds_lit_bufsize ds * 4)
  /\ shz0 s6a_segs m (p_strm p) zsl_SIZE
  /\ (forall P' len', zp_out zp <= P' -> P' + len' <= zp_out zp + (Z.of_nat (length (cs_out_rev (ds_strm ds))) + cs_avail_out (ds_strm ds)) ->
      0 < len' -> shz s6a_segs m P' len')
  /\ stk_shz0 s6a_segs m (sp - FR) (K - FR)
  /\ ck_tabs_shz0 m
  /\ (forall P' len', zp_in zp <= P' -> P' + len' <= zp_in zp + arr_len (cs_input (ds_strm ds)) -> 0 < len' ->
      shz s6a_segs m P' len')
  /\ rwin m (p_window p) (2 * ds_w_size ds) /\ rwin m (p_pending_buf p) (ds_lit_bufsize ds * 4)
  /\ rwin m (zp_out zp) (Z.of_nat (length (cs_out_rev (ds_strm ds))) + cs_avail_out (ds_strm ds))
  (* (B) NULL next_in (unit-d,         YES       ): only a non-empty input has a window *)
  /\ (0 < arr_len (cs_input (ds_strm ds)) -> rwin m (zp_in zp) (arr_len (cs_input (ds_strm ds)))).

(** a slice of an rwin region meets asan_win *)
Lemma asan_win_rwin : forall m R n P len,
  rwin m R n -> R <= P -> P + len <= R + n -> 0 <= len -> len <= 2 ^ 40 -> asan_win m P len.
Proof.
  intros m R n P len (Ha & RLO & RHI & H1 & H2 & H3 & H4 & H4' & H5) HP1 HP2 Hl0 Hl1.
  split; [unfold amem_rng in *; lia|]. split; [exact Hl1|].
  exists RLO, RHI. split; [exact H1|]. split; [exact H2|]. split; [lia|]. split; [lia | exact H5].
Qed.

(** rwin across a change outside the shadow gap *)
Lemma rwin_agree : forall (Fc : franges) m m' R n,
  rwin m R n -> agree_out Fc m m' -> (forall x, in_franges Fc x -> x < SHB \/ HIGHMEM_LO <= x) ->
  rwin m' R n.
Proof.
  intros Fc m m' R n (Ha & RLO & RHI & H1 & H2 & H3 & H4 & H4' & H5) Hag NG.
  split; [exact Ha|]. exists RLO, RHI. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
  split; [exact H4'|].
  unfold shw in *. eapply ShadowKitA.wr_at_agree; [exact H5 | exact Hag |].
  intros i Hi Hin. pose proof (NG _ Hin) as G.
  pose proof (shadow_in_gap RLO ltac:(lia)) as G0. pose proof (shadow_in_gap (RHI - 1) ltac:(lia)) as G1.
  assert (NE : Z.of_nat (nshz RLO (RHI - RLO)) = Z.shiftr (RHI - 1) 3 - Z.shiftr RLO 3 + 1).
  { unfold nshz. replace (RLO + (RHI - RLO) - 1) with (RHI - 1) by lia. rewrite Z2Nat.id; [reflexivity|]. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    Z.div_mod_to_equations. lia. }
  rewrite NE in Hi. unfold shadow_of in *. unfold SHB, HIGHMEM_LO in *. lia.
Qed.

Record DKHA (ROM : (word -> option byte) -> Prop) (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs)
           (ds : deflate_state) (flush : Z) (ra : word) (sp K FR : Z) : Prop := {
  dka_h : DKH ROM mem S p zp ds flush ra sp K FR;
  dka_af : AF6a S p zp ds sp K FR mem;
  dka_al : sp mod 16 = 0 /\ K mod 16 = 0 /\ FR mod 16 = 0;
  dka_fr : FR < K;
  dka_hi : HIGHMEM_LO <= sp - K /\ sp <= 2 ^ 47 }.

(** generic: shadow ranges below 2^47 are apart from LowMem / HighMem addresses *)
Lemma nogap_apart_shadow : forall (Fc : franges) P len,
  (forall x, in_franges Fc x -> x < SHB \/ HIGHMEM_LO <= x) -> 0 <= P -> 0 < len -> P + len <= 2 ^ 47 ->
  disj_franges Fc (shadow_of P) (Z.of_nat (nshz P len)).
Proof.
  intros Fc P len HF HP Hl HT y Hy Hin. specialize (HF y Hin).
  pose proof (shadow_in_gap P ltac:(lia)) as G0. pose proof (shadow_in_gap (P + len - 1) ltac:(lia)) as G1.
  assert (NE : Z.of_nat (nshz P len) = Z.shiftr (P + len - 1) 3 - Z.shiftr P 3 + 1).
  { unfold nshz. rewrite Z2Nat.id; [reflexivity|]. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    Z.div_mod_to_equations. lia. }
  unfold shadow_of in G0, G1, Hy. rewrite NE in Hy. lia.
Qed.

(* rw_cells read only the bytes they cover *)
Lemma rw_cells_eq_on : forall (m m' : word -> option byte) A cs,
  Step.rw_cells s6a_segs m A cs ->
  (forall x : word, A <= bv_unsigned x < A + Z.of_nat (Cells.cells_size cs) -> m' x = m x) ->
  Step.rw_cells s6a_segs m' A cs.
Proof.
  intros m m' A cs [[Hwf (Ha & Hl & Hb)] (Ha' & Hl' & Hw)] E.
  rewrite Cells.cells_bytes_length in Hl, Hb by exact Hwf.
  split; [split; [exact Hwf|] | ].
  - split; [lia|]. split; [rewrite Cells.cells_bytes_length by exact Hwf; lia|].
    intros i Hi. rewrite Cells.cells_bytes_length in Hi by exact Hwf. rewrite <- (Hb i Hi).
    unfold Mem.mrd. rewrite E; [reflexivity|]. rewrite Mem.wa_unsigned by lia. lia.
  - split; [lia|]. split; [lia|]. intros i Hi. unfold wview. rewrite E.
    + exact (Hw i Hi).
    + rewrite Mem.wa_unsigned by lia. lia.
Qed.

(** the runtime cells (D6A/RtCellsA) are all inside the image *)
Lemma rt_cellsA_agree : forall (Fc : franges) (m m' : word -> option byte),
  rt_cellsA m -> agree_out Fc m m' -> (forall x, in_franges Fc x -> ~ (IMG6A_LO <= x < IMG6A_HI)) -> rt_cellsA m'.
Proof.
  intros Fc m m' (SB & UA & UG & RT & LY) Hag NIx.
  assert (NI : forall x : word, IMG6A_LO <= bv_unsigned x < IMG6A_HI -> m' x = m x).
  { intros x Hx. apply Hag. intro Hin. exact (NIx _ Hin Hx). }
  unfold rt_cellsA. split; [|split; [|split; [|split]]].
  - destruct SB as [G V]. split; eapply rw_cells_eq_on; [exact G | | exact V | ];
      intros x Hx; apply NI; cbn [Cells.cells_size Cells.csize] in Hx; unfold A_SHGOT, A_SHVAR, IMG6A_LO, IMG6A_HI in *; lia.
  - unfold uar_on in *. eapply rw_cells_eq_on; [exact UA|].
    intros x Hx; apply NI; cbn [Cells.cells_size Cells.csize] in Hx; unfold A_UAR, IMG6A_LO, IMG6A_HI in *; lia.
  - eapply rw_cells_eq_on; [exact UG|].
    intros x Hx; apply NI; cbn [Cells.cells_size Cells.csize] in Hx; unfold A_UARGOT, IMG6A_LO, IMG6A_HI in *; lia.
  - destruct RT as (R1 & R2 & R3 & R4). unfold RtCellsA.rt_asan_mem.
    repeat split; (eapply cell_agree_out; [exact Hag | | | | eassumption]);
      try (intros x Hx Hin; pose proof (NIx x Hin) as NO; unfold IMG6A_LO, IMG6A_HI in NO; lia); cbn; lia.
  - destruct LY as [L1 L2]. split; eapply rw_cells_eq_on; [exact L1 | | exact L2 | ];
      intros x Hx; apply NI; cbn [Cells.cells_size Cells.csize] in Hx; unfold IMG6A_LO, IMG6A_HI in *; lia.
Qed.

(** the deflate state's arrays read only bytes inside the state *)
Lemma dsl_arrays_agree6a : forall F (m m' : word -> option byte) S ds,
  dsl_arrays s6a_segs m S ds -> agree_out F m m' -> disj_franges F S 5968 -> 0 <= S -> S + 5968 <= 2 ^ 64 ->
  dsl_arrays s6a_segs m' S ds.
Proof.
  intros F m m' S ds (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9) Hag Hd H0 H1.
  repeat split; (eapply cells_agree_out; [exact Hag | | | | | eassumption]; [intros x Hx; apply Hd; lia | lia | lia | lia]).
Qed.

(* BR across a change apart from the state and the pending buffer, inside BR's frame list *)
Lemma BR_agree_far : forall F mem0 S p PBL (m m' : word -> option byte) s (Fc : franges),
  BRH F S p PBL -> BR6a F mem0 S p PBL m s -> agree_out Fc m m' -> (forall x, in_franges Fc x -> in_franges F x) ->
  disj_franges Fc S dsl_SIZE -> disj_franges Fc (p_pending_buf p) PBL ->
  (forall x, m x <> None -> m' x <> None) ->
  BR6a F mem0 S p PBL m' s.
Proof.
  intros F mem0 S p PBL m m' s Fc HL (A & B & C & D & E & G & H & I & J) Hag HFc DS DP HGR.
  destruct HL as (HS & HPB & Hdisj & _). unfold BR. unfold dsl_SIZE in *.
  pose proof (proj1 HS) as HS0. pose proof (proj2 HS) as HS1.
  split; [eapply dsl_scalars_agree; [exact A | exact Hag | exact DS | exact HS0 | unfold dsl_SIZE; lia]|].
  split; [eapply dsl_arrays_agree6a; [exact B | exact Hag | exact DS | lia | lia]|].
  split; [exact C|].
  split.
  { destruct (Z_le_gt_dec PBL 0) as [Hz|Hz]; [intros i Hi; lia|].
    eapply cells_agree_out; [exact Hag | intros x Hx; apply DP; lia | lia | lia | lia | exact D]. }
  split; [exact E|].
  split; [eapply agree_out_trans; [exact G | eapply agree_out_weaken; [exact Hag | exact HFc]]|].
  split; [intros x Hx; apply HGR; apply H; exact Hx|]. split; [intros x Hx; apply HGR; apply I; exact Hx|].
  intros x Hx. apply HGR, J, Hx.
Qed.

(** the zero shadow of a sub-range *)
Lemma shz0_sub : forall (m : word -> option byte) P len P' len',
  shz0 s6a_segs m P len -> 0 <= P -> P <= P' -> P' + len' <= P + len -> 0 < len' ->
  shz0 s6a_segs m P' len'.
Proof.
  intros m P len P' len' H HP H1 H2 Hl. unfold shz0, Arr.u8ro in *. destruct H as (H0 & Hb & H).
  rewrite repeat_length in Hb, H.
  assert (NE : forall a l, 0 <= a -> 0 < l -> Z.of_nat (nshz a l) = (a + l - 1) / 8 - a / 8 + 1).
  { intros a l Ha Hl'. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). reflexivity. }
  pose proof (NE P' len' ltac:(lia) Hl) as N'. pose proof (NE P len ltac:(lia) ltac:(lia)) as N.
  unfold shadow_of in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  split; [Z.div_mod_to_equations; lia|]. split; [rewrite repeat_length; Z.div_mod_to_equations; lia|].
  intros i Hi. rewrite repeat_length in Hi. rewrite nth_error_repeat by exact Hi.
  set (j := P' / 8 + Z.of_nat i - P / 8).
  assert (Hj0 : 0 <= j) by (subst j; Z.div_mod_to_equations; lia).
  assert (HjN : (Z.to_nat j < nshz P len)%nat) by (subst j; Z.div_mod_to_equations; lia).
  specialize (H (Z.to_nat j) HjN). rewrite nth_error_repeat in H by exact HjN.
  replace (P / 8 + SHB + Z.of_nat (Z.to_nat j)) with (P' / 8 + SHB + Z.of_nat i) in H by (subst j; lia).
  exact H.
Qed.

(* a callee whose effect may reach its stack window's shadow, but gives that shadow back zero, changes only the window *)
Lemma stk_out_tighten : forall (m m' : word -> option byte) spc STK,
  agree_out (stk_out spc STK) m m' -> stk_shz0 s6a_segs m spc STK -> stk_shz0 s6a_segs m' spc STK ->
  0 <= spc - STK -> 0 < STK -> spc <= 2 ^ 47 ->
  agree_out [(spc - STK, STK)] m m'.
Proof.
  intros m m' spc STK Hag Z0 Z1 H0 H1 H2 x Hx.
  pose proof (bv_unsigned_in_range 64 x) as BX. change (bv_modulus 64) with (2 ^ 64) in BX.
  unfold stk_shz0, shz0, Arr.u8ro, Mem.bytes_at in Z0, Z1.
  destruct Z0 as (A0 & A1 & A2). destruct Z1 as (B0 & B1 & B2). rewrite repeat_length in A1, A2, B1, B2.
  set (s0 := shadow_of (spc - STK)) in *. set (n := nshz (spc - STK) STK) in *.
  destruct (Z_lt_dec (bv_unsigned x) s0) as [L|L];
    [|destruct (Z_lt_dec (bv_unsigned x) (s0 + Z.of_nat n)) as [In|In]].
  - apply Hag. cbn [stk_out in_franges]. fold s0 n. intros [Hin|[Hin|[]]]; [apply Hx; left; exact Hin | lia].
  - (* a shadow byte of the window: 0 before and after *)
    pose proof (shadow_in_gap (spc - STK) ltac:(lia)) as G. fold s0 in G. unfold SHB in G.
    set (i := Z.to_nat (bv_unsigned x - s0)).
    assert (Hi : (i < n)%nat) by (subst i; lia).
    pose proof (A2 i Hi) as Ra. pose proof (B2 i Hi) as Rb. rewrite nth_error_repeat in Ra, Rb by exact Hi.
    assert (Ex : Mem.wa (s0 + Z.of_nat i) = x).
    { subst i. rewrite Z2Nat.id by lia. replace (s0 + (bv_unsigned x - s0)) with (bv_unsigned x) by lia.
      unfold Mem.wa. apply stdpp.bitvector.definitions.Z_to_bv_bv_unsigned. }
    rewrite Ex in Ra, Rb.
    change s6a_segs with DAUImg.psegs in Ra, Rb.
    rewrite (DAUImg.ref_mrd_overlay m x) in Ra by (unfold HIGHMEM_LO in G; lia).
    rewrite (DAUImg.ref_mrd_overlay m' x) in Rb by (unfold HIGHMEM_LO in G; lia).
    congruence.
  - apply Hag. cbn [stk_out in_franges]. fold s0 n. intros [Hin|[Hin|[]]]; [apply Hx; left; exact Hin | lia].
Qed.

Section KitA.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp K FR : Z).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Local Abbreviation GDo := (GDo S p zp ds sp K FR).

(* the regions, each in LowMem or HighMem *)
Lemma regions_amem :
  amem_rng (sp - K) K /\ amem_rng S ds6_SIZE /\ amem_rng W (2 * ws) /\ amem_rng PV (2 * ws) /\ amem_rng HD (2 * hs)
  /\ amem_rng PB PBL /\ amem_rng strm zsl_SIZE /\ amem_rng OUTB (OLEN0 + AV0).
Proof.
  pose proof (zrh_band _ _ _ _ _ _ _ HL) as B. unfold zr_regions in B.
  repeat match type of B with Forall _ (_ :: _) => apply Forall_cons_iff in B; destruct B as [? B]; cbn [fst snd] in * end.
  repeat split; assumption.
Qed.

(* every byte DI lets a walk write lies in LowMem or HighMem *)
Lemma GDo_nogap : forall st x, in_franges (GDo st) x -> Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 ->
  x < SHB \/ HIGHMEM_LO <= x.
Proof.
  intros st x Hx Hle. pose proof regions_amem as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  unfold amem_rng, SHB, HIGHMEM_LO in *. unfold DeflKit6a.GDo in Hx. unfold ds6_SIZE, zsl_SIZE in *. cbn [in_franges] in Hx.
  lia.
Qed.

(* and outside the image *)
Lemma GDo_noimg : forall st x, in_franges (GDo st) x -> Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 ->
  ~ (IMG6A_LO <= x < IMG6A_HI).
Proof. intros st x Hx Hle Hi. exact (GDo_img _ _ _ _ _ _ _ _ _ _ _ HH st x Hx Hle Hi). Qed.

(** (B) the input's band, from ZRH6a: it holds at next_in = NULL, len = 0, where AF6a's window is guarded *)
Lemma regions_amem_in : amem_rng INP (arr_len (cs_input (ds_strm ds))).
Proof.
  pose proof (zrh_band _ _ _ _ _ _ _ HL) as B. unfold zr_regions in B.
  repeat match type of B with Forall _ (_ :: _) => apply Forall_cons_iff in B; destruct B as [? B]; cbn [fst snd] in * end.
  assumption.
Qed.

(** AF across any change at LowMem / HighMem addresses outside the image *)
Lemma AF_agree_gen : forall (Fc : franges) (m m' : word -> option byte),
  AF m -> agree_out Fc m m' -> (forall x, in_franges Fc x -> x < SHB \/ HIGHMEM_LO <= x) ->
  (forall x, in_franges Fc x -> ~ (IMG6A_LO <= x < IMG6A_HI)) ->
  AF m'.
Proof.
  intros Fc m m' (RTC & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & TB & HI & WW & WPB & WOUT & WIN) Hag NG NIx.
  pose proof regions_amem as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof HWF as HWF'. pose proof (wf_wsz _ HWF') as Wws. pose proof (wf_hsz _ HWF') as Whs. pose proof (wf_lbs _ HWF') as Wlbs.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK. pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  unfold amem_rng, SHB, HIGHMEM_LO in A0, A1, A2, A3, A4, A5, A6, A7. unfold ds6_SIZE, zsl_SIZE in *.
  unfold AF6a. split; [exact (rt_cellsA_agree Fc m m' RTC Hag NIx)|].
  split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]]]]].
  - eapply shz0_agree; [exact Hag | | exact H1]; apply nogap_apart_shadow; [exact NG | | | ]; unfold ds6_SIZE; lia.
  - eapply shz0_agree; [exact Hag | | exact H2]; apply nogap_apart_shadow; [exact NG | | | ]; lia.
  - eapply shz0_agree; [exact Hag | | exact H3]; apply nogap_apart_shadow; [exact NG | | | ]; lia.
  - eapply shz0_agree; [exact Hag | | exact H4]; apply nogap_apart_shadow; [exact NG | | | ]; lia.
  - eapply shz0_agree; [exact Hag | | exact H5]; apply nogap_apart_shadow; [exact NG | | | ]; lia.
  - eapply shz0_agree; [exact Hag | | exact H6]; apply nogap_apart_shadow; [exact NG | | | ]; unfold zsl_SIZE; lia.
  - intros P' len' HP1 HP2 Hpos. eapply shz_agree; [ | exact Hpos | exact Hag | | exact (H7 P' len' HP1 HP2 Hpos)]; [lia |].
    apply nogap_apart_shadow; [exact NG | | | ]; lia.
  - eapply stk_shz0_agree; [exact Hag | | exact H8]; apply nogap_apart_shadow; [exact NG | | | ]; lia.
  - destruct TB as (T1 & T2 & T3). unfold ck_tabs_shz0.
    split; [|split].
    + eapply shz0_agree; [exact Hag | | exact T1]; apply nogap_apart_shadow; [exact NG | lia | lia | lia].
    + eapply shz0_agree; [exact Hag | | exact T2]; apply nogap_apart_shadow; [exact NG | lia | lia | lia].
    + eapply shz0_agree; [exact Hag | | exact T3]; apply nogap_apart_shadow; [exact NG | lia | lia | lia].
  - intros P' len' HP1 HP2 Hpos.
    pose proof (WIN ltac:(lia)) as (AIN & _). unfold amem_rng, SHB, HIGHMEM_LO in AIN.
    eapply shz_agree; [ | exact Hpos | exact Hag | | exact (HI P' len' HP1 HP2 Hpos)]; [lia |].
    apply nogap_apart_shadow; [exact NG | | | ]; lia.
  - exact (rwin_agree Fc m m' _ _ WW Hag NG).
  - exact (rwin_agree Fc m m' _ _ WPB Hag NG).
  - exact (rwin_agree Fc m m' _ _ WOUT Hag NG).
  - intros Hl. exact (rwin_agree Fc m m' _ _ (WIN Hl) Hag NG).
Qed.

(** AF across any change confined to GDo *)
Lemma AF_agree : forall (Fc : franges) st (m m' : word -> option byte),
  AF m -> agree_out Fc m m' -> (forall x, in_franges Fc x -> in_franges (GDo st) x) ->
  Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 ->
  AF m'.
Proof.
  intros Fc st m m' HAF Hag HG Hle. apply (AF_agree_gen Fc m m' HAF Hag).
  - intros x Hx. exact (GDo_nogap st x (HG x Hx) Hle).
  - intros x Hx. exact (GDo_noimg st x (HG x Hx) Hle).
Qed.

(* and inside the output buffer, at any length (the stream's output grows into it) *)
Lemma AF_wbytes_out : forall (m : word -> option byte) (b : Z) bs,
  AF m -> OUTB <= b -> b + Z.of_nat (length bs) <= OUTB + (OLEN0 + AV0) ->
  AF (wbytes m (zw b) bs).
Proof.
  intros m b bs HAF Hb0 Hb1. pose proof regions_amem as (_ & _ & _ & _ & _ & _ & _ & A7).
  pose proof (zrh_O _ _ _ _ _ _ _ HL) as HO. unfold amem_rng, SHB, HIGHMEM_LO in A7.
  apply (AF_agree_gen [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. unfold SHB, HIGHMEM_LO. lia.
  - intros x [Hx|[]] Hi. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
    unfold ZRF. cbn [in_franges]. do 7 right. left. lia.
Qed.

(* a store inside GDo keeps AF *)
Lemma AF_wbytes : forall st (m : word -> option byte) (b : Z) bs,
  AF m -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  sub_franges (GDo st) b (Z.of_nat (length bs)) -> Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 ->
  AF (wbytes m (zw b) bs).
Proof.
  intros st m b bs HAF Hb0 Hb1 HG Hle.
  apply (AF_agree [(b, Z.of_nat (length bs))] st m); [exact HAF | | | exact Hle].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. apply HG. lia.
Qed.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.

(** DI across a change inside the free stack window (a callee's stack writes) *)
Lemma DI_agree6a : forall m1 M M' X (Fc : franges),
  DI ROM mem S p zp ds sp K FR m1 M X -> agree_out Fc M M' ->
  (forall x, in_franges Fc x -> sp - K <= x < sp - FR) ->
  (forall x : word, in_franges Fc (bv_unsigned x) -> M x <> None) ->
  (forall x, M x <> None -> M' x <> None) ->
  DI ROM mem S p zp ds sp K FR m1 M' X.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflKitA6a ()) [] "#&D4p%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1!s9%7O1S18g002;Q10Q11Q15!s@%9O1S1:pB1!t7$;Q!s%$g002]g004Cg005NS1<p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kp,2FRf4f3f1O<g006ff1f4f3O3g0083S1=g008QS1>f3f0O2g009_S1?g00::S1@g00:VS1A!sw+O2S1Bf1!sP$;3S1Cf1Q!sE+2FRO2S1DO2O2S1E!u;%i201xpB1120Q18Q1>f4g00;OQ17f0O2!sp$<9S1Fg00<RS1GQ1:f8f1O1g00<lS1HQ!v3%IO3O1S1J!s}%!sx-FQ!s['0O1Q!sN%Q!sN1f4Q!vRR9f8f6O<Q!v&$=NS1Kg00>US1Lg00@0S1MQ!xe7@NS1N!s7'N!s%7!sA+!y4&OO1S1P!y/%!s$,S1Q!s93O1S1RQ!tF7!sx'QO1S1S!s\5T!s\:NQ!sT7Ug00A3!v?>O6S1V!ve1g00BKS1Wg00BhS1X!sW$O1!tF$!{e$YO2S1Zf9f7O;!vr%DMS1[!wYP:f9g00EeS1\f7!y5$GES1]!s2&HcS1^!s2&JAS1_f7O1O?Q1?!y5$=g00K_S1`f7O1Q1`!tp&O3!sG/M?S1a!sG%a!sG-GQ1=Q1X!s?%!uR'O3O2O2O2!yoS;f9f8O<f0Q1KQ1LQ1RQ1TQ1UQ!vr3Q1Zf;f9!vN$Q!vIR=f<Q1\f:O1Q1]!s,%^!s,%_f:!v50Q1`!s?%!v06Q1a!sB%!v'7:!v'9!tyT>f=Q1\f;!ty%!s,$^!s,%_f;!ty4;!ty>;!ty;;!ty5!w|S?f=f<!w|%!uUQ@f?Q1\f=!uU%!s,$^!s,%_f=!uU4>!uU>>!uU;>!uU5g00Nb!tvC5flushp,2ra!u'1p,2HHO<!tL$?Q1@!s?&spO2!s4$2spg00PD!#3]&!#4x%b!s6$!#5E1!sB&cO1S1d!#3i&eO2S1f!#8u$g!t5+g00PaS1hp,1S!t8$g00Q?S1ip,1S!#4q3N!s+1!#6['!t?&jO1S1k!#542!sB%lO2Q!tM'm!tM'CQ1hg00Q\S1np,1pO1!tR$Q1iQ!s7'Q1WQ1b!wg-2S1oO2S1p!su+q!uD+!su%RjS1r!su3!s7&Q!sc%s!sc+t!sc2T6S1u!sc3u!tZ1a!tZ-vO2S1w!su+x!su2UBS1y!su3!s7&Q1ZO2S1z!sc+{!sc2VUS1|!sc3!s7&!wb4!x\$}!w7,~O2S20!t&'21!t&2WaS22!zX$!t'-!s8+Q1ig00XmS23g00YMS24!#7T$YmS25Q1_!ux'1O2S26O1S27g00[NS28!sD/S29O2S2:O2S2;!tZ+<!tW/]1S2=!tW-C!tW$!s8'g00^<S2>!tL%_TS2?!t-1@O2S2AO2S2B!t-+CO2S2DO2S2EO2S2FO2S2GO2S2HO2S2IO2S2J!#66%gQ2J!#4FRDfBfA!#4F$!se%?Q1mQ2I!snSHfFfE!sn%!se%?Q1qQ2H!snSLfJfI!sn%!se%?Q1tQ2G!snSPfNfM!sn%!se%?Q1xQ2F!snSTfRfQ!sn%!se%?Q1{Q2E!snSXfVfU!sn%!se%?Q21Q2D!snS\fZfY!sn$!se&?Q2<Q2C!snS`f^f]!sn%<Q2Cg00a3!#8>g@Q1h!s;$!#8:&FRp!#In$2KO2fS!#;FRdfcQ1\fa!#;F$!s,$^!s,%_fa!#;F%g00bNS2LQ1Lfd!#6l,MQ13!},$cWS2Mg00d6S2NO1Q!}:$Q1\fbO!#KQ$dUS2O!s:/O7!vy$!sy'!#6p'bQ2M!s%$N!}i%P!sr']!s^%Q!sm&]!sm8u!sm-!s`+^!s`1^!s`-g00emS2Q!se&!#6,%!vJ&1SQ1_!sS$6!sQ%g>S2R!sQ$!sH$!sD'4!sD%hMS2S!sA23!sA%j0S2T!w\Pefd!sj'<g00kLS2U!sN$!v_&!uw&!uD&!sQ'5!#Ck$O!#FvWffdfc!zp%!vm$f!xW4!w^'!xM,d!vw/!s5&!wY/g!xH1!x;-e!x;1e!s`6!x;:!s`0^!s`0Q!s`&!x67e!x6&Q!x1%g!wn+e!x1&Q2S!s<23!s<$!x#Qhfg!se'<Q!wz-e!wz%!s,$!u'$!sL'!wz2!uv'h!vX<f!vX1f!vX3h!vX<!s`0^!s`0Q!s`&!vX7f!vX1h!vB+f!vX-!s<1!vXWifh!se'!vX0f!vX%!s,$!u'$!sL'5!{R]jfhfg!{R-j!w4<h!w41h!w43k!w4<i!w41i!w43k!w49i!w41k!vv+i!w4-!s<1!w4Wlfk!se'!w40i!w4%!s,$!u'$!sL'5!zd7l!ut<j!ut1j!ut3l!ut9j!ut1l!u^+j!ut-!s<1!utWmfl!se'!ut0j!ut%!s,$!u'$!sL'5!z$[nflfk!z$-n!vP<l!vP1l!vP3o!vP9m!vP1o!v:+m!vP-!s<1!vPWpfo!se'!vP0m!vP%!s,$^!s,%!sL%5!yD0!u8$p!u89n!u81p!tz+n!u8-!s<1!u8Wqf!se+!u80n!u8%!s,$^!s,%!sL%5!x`Yrfpfo!x`%!ul$r!ul9p!ul1s!uV+q!ul-!s<1!ulWtfs!se'!ul0q!ul%!s,$^!s,%!sL%5!w|-!th$t!tR+r!th-!s<1!thWuft!se'!th0r!th%!s,$^!s,%!sL%5!wTWvftfs!wT%!uD$v!u-+t!uD-w!s<+u!uDZxfw!se'!uD0u!uD%!s,$^!s,%!sL%5!w++Sfx!tM+v!tMZyfx!se'!tM0v!tM%!s,$^!s,%!sL%5!viUzfxfw!vi%Sfz!u%+x!u%Z|f{Q1_fy!u%3y!u%%!s,$^!s,%!sL%5!vN&!t5Q}f|Q1_fz!t53z!t5%!s,$^!s,%!sL%5!v6S~f|f{!v6%!tiPp+01@f~Q1_f|!tl3}!tl%!s,$^!s,%_f}O1O5f0!sN/~!sN%!s,$^!s,%_f~!u<%!#by&!#H|&!t>$O1O2Q1o!#cA-!#@z&!sF-!#ch6!#:G&!sM-a!sM2g00leS2VQ!#Yo$!sO&1Q2@!so/1iQ23Q24!s{$5!sO/O2O1S2WQ!#[^$!s<'S2XO2Q2:!sj&@Q1hQ!s9$1@Q27Q2WO!#Gh/<!wJSDp+01Bp+01!#ZG%!vT4B!vTBC!vTIC!vT9Q!vO/C!vOKC!vO,Y!vO,!s<$S2Z!vO5Z!vO,Y!vO1!uH7D!uHID!uHFD!uHKD!uH,[!uH,!s<$S2\!uH5\!uH,[!xo`Hp+01Fp+01E!xo5!v,$F!v,IG!v,FG!v,KG!v,,]!v,,!s<$S2^!v,5^!v,,]!xM>!tw$H!twFH!twKH!tw,_!tw,!s<$S2`!tw5`!tw,_!w|^Lp+01Jp+01I!w|5!u\$J!u\FK!u\KK!u\,a!u\,!s<$S2b!u\5b!u\,a!wS2!tN/L!tNKL!tN,c!tN,!s<$S2d!tN5d!tN,c!w&\Pp+01Np+01!#fj%!u31N!u3KO!u3,e!u3,!s<$S2f!u35f!u3,e!{-3!t/8P!t/,g!t/,!s<$S2h!t/5h!t/,g!v:ZTp+01!s0$Q!z>-!tl8R!tl'!ti,!s9&!tf3!sE'!$'}$!tr+!sx4!sF&!s&$2!sf6T!sfBT!sf,!uqVXp+01Vp+01!#k9%!tK1V!tKBW!tK,g00n9S2i!tPC!#j9@Q2N!#bz&g00oWS2jg010BS2k!sA-O!#s7$h!#cU&O2S2lg010ZS2mg011?S2n!tw$kQ23Q1Cg011^S2oQ2NQ1hg012@S2p!xT$hO2S2q!#d?'!#dO'!sD%!t-,rO<g012ZS2sg013:S2tO1g013fS2uQ!s3&4FS2vQ1=!s3%dS2w!s3'5BS2xg015fS2y!s;'6QS2zg0170S2{Q2{g017PS2|g0180S2}Q1=g018[S2~!tz+30g019>S31Q!s<&!tr+32O4g019eS33O7g01:EQ!t;&Q2|O2S34g01:gf0f2Q2pg01;YS35g01<9S36O2Q1GQ!s6%Yf0f2O2Q36O3dg01=E!tO%f1O3O4S37i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q2lf0i247__arith!s<$4O4Q2j!wk$!#h]&M!s%7PO1S38O1S39O1S3:O1S3;O1S3<O1S3=O1S3>!y%&!x+&!$%T%4O1S3?O1S3@O2S3AQ2mQ!y/1Q2o!xi5rQ3>Q3@!xr&!sb%BO<Q2s!xV$Q!x^&Q!xY&Q!xT&Q2x!w5,zQ!x@$Q2|Q!x6$Q32Q!wy+!sy%CO4Q33O7Q34Q37!vg%!v[%!vR&3Af0!vG'O@g01=dS3Dg01?1S3Eg01?M!w\$=O2S3FQ2Ng01?m!|_%1S!|l'!}4-O6S3Gg01AFS3H!sa%!|T$hO4S3IO4S3JQ3EQ3F!v2+3GQ3IO4O2Q!~8hP!x^'NQ2P!}|,bO2S3K!wd:NQ1hQ2qQ2PQ1b!}N'!sX$L!wZd0!wZ,!sy%M!wZDK!wZ,!uC'PQ!z>+b!xJ&N!uC:!u:$3L!yw&!ylfMQ31Q!yaFN!ya/Q3DQ!xY,P!xTr38!xT,38!#7R/!$3l'3OO2S3P!xaB38Q3O!}='!sX$Q!xao!sy%R!vZDP!xa438!xa+3O!xa&S!uC9!u:%3Q!xamR!xaJS!xa<38!xas9!xa-9!xa,YO2S3T!xTC9Q1Y!~7'!sX$U!~7p!sy$V!vMDT!xT59!~7,Y!xT&W!xT:!u:$3U!xTmV!xTJW!xT=9!xTs:!xT-:!~70jO1S3XO2S3Y!x\C:Q3X!~2'!sX$Z!~2p!sy$[!vUDY!x\5:!~2,X!x\&\!x\:!u:$3Z!x\m[!x\J\!x\=:!x\s;!x\-;!x\0OO1S3]O2S3^!x\C;Q3]!x\'!sX$_!x\p!sy$`!vUD^!x\5;!x\,]!x\&a!x\:!u:$3_!x\m`!x\Ja!x\=;!x\s<!x\-<!x\0cO1S3bO2S3c!x\C<Q3!#C%&!sX%d!x\p!sy$e!vUDc!x\5<!x\,!#C%&f!x\:!u:$3d!x\me!x\Jf!x\=<!x\s=!x\-=!x\05O1S3gO2S3h!x\C=Q3g!x\'!sX$i!x\p!sy$j!vUDh!x\5=!x\,g!x\&k!x\:!u:$3i!x\mj!x\Jk!x\==!x\,g01AfS3l!$\pEp+01ap+01`!$\vVp+01c!si$!#p8%`O1!#jQ%!s0$^!s0+_!s0&O?S3m!#`[,`!sH+!$Xd8!sE+!#fD-!sB%X!sB+!$Xj0S3n!uy$BA!ug;b!ul,p+01_g01Ch!|-aO<p!#^R&]!tl$>!t,$f0O2S3op+01^f1!s4%pQ1Eg01ECS3q!#`I&Bf!u/$rQ1Cf2Q1iQ1Bp,1K!#d&$g01E]S3s!sS%p,1Sf2!zg$!sQ$p,1Sg01F7S3t!sV%S3uQ!sT'!$Bc'!sY-p!sK%v!sK-r!sK4s!sK%w!sK-u!sK4w!sK%x!sK-y!sK4z!sK%y!sK-|!sK4!$Vk+g01GAS3z!uB'{!s^,!$V1'!vL%|!sb%2;!vC&HOS3}O2!s$/g01HlS3~!#ba2c!#ba$S40O1S41!#cH&3Q!s7%2O2S43Q3~Q26O1S44!sG'7O2S45g01IQQ1bQ1eO2S46Q3K!sG&1e!#5m+fO2!$na'000S47!sK'bO2S48g01J9S49g01JU!st%f1O3pB0000i252HapB0125S4:Q48Q49!sf'!t$/!sF$;p-0Q!#Z8%=!#a6$K9S4<Q2tg01KYS4=g01LES4>!sD%LnS4?Q1=Q38O2S4@Q!s?$Q!s:%!#d^'S4A!s9'NO2S4BO3O3g01MWS4CO2!#5J&O3Q!#cS+NCS4D!sr$D!t9%NaS4EQ1=f4O2S4Ff2!#5q&O4S4Gf1Q!sD%3O2S4HO4S4IQ!#d/+O?S4J!#676g01OcS4K!#6S8!#8|@g01PGS4Lg01PnS4!#^M$!tl$N!#7#%S4Og01QQS4P!sp7f6O6O7Q1HQ2{O1Q!tp9Q!tkVg01R5S4Q!v^$!tf%!v6$R!s4'!$d-%2S4SO3S4TQ4L!sA'N!sA+U!u<+V!v%A4UQ31Q!t=&RQ4NO3!sa&O7S4W!uW,!u@9!t,Hg01RXS4X!s7$TQ!u-%Y!t5+O8O8!#;5:i264__x1!{l$6i274__x2!s4$7i284__x3!s4$8i294__x4!s4$9i2:4__p!s^%:!|%2!#p;'f3O2f4O!#pL'Af!#3]$4Z!zJ%[Q1Cf3!s>%4O!#t3+!sQ$2!sJ%\!sg%Cf4Q1iQ4\f!$p5%!~V/!}Z$6!s+$7!s+$8!s+$9!s+$:f0Q2!#9=$f7!#9H%spfvf5O!v/%4i2;6__sat9!s6$;i2<7!s6$1!#>H$<i2=5cstr!s5%=i2>4cstr!s4$>O3Q1>Q4<Q3FQ!#f;+!#9R$4!s>2p,1SQ3tO4S4]!sY4!$Ty'oO4S4^!sF4r!sF0_!sF4!$F3'vO4S4`!sF4!$hu,4S4a!sF4!$hX&3zO4S4b!sF3!$gs+2:O4Q2sQ3FO1S4cO3!s$1f2O2eQ1>Q1V!s1$i2?3HFc!vL$?i2@2Hx!yM$@!s+$0!yG+p,1Sf0!x[%0!#<d+S;S4d!y3'>p+01af!}:$ep+01_f2f0O2S4fQ1?Q!#=t'!%%v$4gQ!#:64d!#:6&hO1S4i!#:6,h!s>%jQ44Q45Q46Q47Q4:Q4;p-0!{J4=Q4<Q2tQ4=!#8$/3:O2!s7'!#8B1PO2Q!#8/$O3Q4CO2!sh:9!sh0A!sU,!#8['O3S4k!#G-'!#8[%Gf!s1'!#8L%f3!sA'EQ1=f5O2S4lf5!#8k-mO4O4!#Gg'!#6dl!#60&kO2S4nQ4LQ!#61'!#6-G!#4z$n!#a`&lO2O3S4o!#5&'!#8gAg01TIS4p!u-VY!t{$n!t{Io!sS$T!teK!#84;OQ!#;L97!#;LG!#9=,!sm98O6S4qO8O8S4r!#8^>!#8V$!#8N$!#8F$!#8>&A4__x5!s4$A!#8D$i2B4__p!#8|$B!|19!~7$f4!#8D$s!#E_&f4!xA%2O2Q3s!}8$iQ4Z!sL%t!zg%u!s=%f5!sQ$Q4Z!#8l-h!sJ%vf7!#9$-3f4O2f5!#3H$5!s8%6!t5%S4wf:!#DY0x!#98KA!#9>$!s+$Bf0Q3}Q2!#wp&FRf8!#9K+7f@fwf5O;!#9O$!#9E$!#9:$!#91$!#9%$!#5a&C3Hin!v]$CQ1FQ4eO1S4ye!#5t-g01TmS4zp+01_p,1SQ4dO3e!vz+!#J++!#68+z!vI$4eQ4fQ4gQ4iQ!#5&L1=Q!#3`4!s+%Ff2!s1'lf6!#3L-{O4!#4&;!s6'6!#44%6O2S4|O4S4}!#4&~=Q1dO2S4~!#4&Z~g01V=S50!sx-2!#jn$51O2Q3VO3O3S52!~[M!#4=\~!u6H52!#4=lq!#3}f9O6S53O8O8S54!#3}V!#3u$i2D4__x!sF%D!#4'$!#3{?!#3~&5f2O2S55!#3~'5Q1Wf4Q1!$H,'!#4,%4t!zV$56!#3{%6Q1Wf5!sN&!#4&,4vf8O2Q4wf;!#3S/57!#3SQD!#3Y6!#C%,!#Ye&!#3h5<fwf5O<!#3hF!#3a%!#3Y1Q!#3T%!#D@/3ep+01ZO@Q3lQ3mQ3ng01V`!#ZP`p!#]R&!#[T$!#]WJ!#5B$!$=Q&]Q1=Q3oQ3pQ1EQ!#Zn$!#Zd/Q1A!tE+O2S58!xI,!#ZD$!#Y}$!#Y^$!#Y?$!#Xx$!#XF'!#X5&!%/Y/4!y9+!#X?1Q41Q43!#6O4!z?0!#c22!#Sy+!|]G!#Os]Q!#On+!#Q'$S!#Q'$!#Q,+!}=U!|i5Q1Af0f1O2!#\N,Af0f!%?j,!#OD'iQ4Z!#O7$!#OJ%!#YQ/!|66f0!#Nl35O5!{WA!#ND9Q58!#NC'!#N1'!#Mr'!#M['!#MD'!#M,'!#Ln>42O4Q!#Lf<g01X>!#fUB!#^c,8!s_$!}h-!}^&p+01[!w8-n!#>#3pO!#>#w!#=N/4Q4|O4f2Q4l!#=|$H!#=K~1PO2S59!#=KY59Q!#=F$3M!sv'OO2O3S5:O3S5;!#=A~!#=A%59!#=AH;!#=A:!#;o^!s+$!#;gK!#;^1Q1b!}W,Q3sQ!#;T/Q1bf!$j-$!#;T%!#;9`S5<!#;<+!#XG'`!#;<<?!#;<l!#Y^,!#Go/r!|n4sO!#Go|l!#GZ,4}f3!#Gv+!|n~Q1NQ1OO1O2S5=!|s[=Q!|]%>!|]~!|]+=!|]I>!|]~!|]-Q!zu/r!zuF>!zumr!zu:u!zu4w!#8e}4lf4!zi,f2Q4}!#8e~!#8e&}O2S5?!zp[?!#8e35O2!#N}$@!{'~!{'+?!{'I@!{'~!{';!#g['a!{'==!{'m!#hr,!{'0|!{'320!{'^!{$Am!{$2!s2,!{,~!{,%6O2S5A!{,[A!#d=&~!#@c$B!zz~!zz+A!zzIB!#Vy;r!zzb!#@X@?Q!#b50~!#@N+!#ay-~!#@G+!#a/b!%2J-!|83;!#a4L!|8C!%Zv'~!|80!%XX'!|9-B!#I}~!#I}+{!|<5!sO66!s<'|!#aZ-O4!#@p~!#@p/2Q5!#r?$5C!|w[C!#Ad+!sr%O3S5D!||~!||+C!||ID!#J\~!#J\H!},/f5!}+7!#_9$E!#JOh!}4+2A!{j,!}869!#:Jk!t4+Q2A!}912!}95;!}9a1!#k<G!|f'7!};-7!|r0!#C89!sW:!#xn+!s+%EQ1=f7O2!t/=!#Ka~1N!&&_$2S5F!}o[F!#^<&!~i'3?O1O2!t0,!s6%!#D%$G!~/~!~/+F!~/IGQ!#l$j53!#l$f:O6O8!s$%!#3S^i2E4__x!sF%E!#3aH!#=k45E!#=k8if6f7!#W:-!#kh$9!#kh$<!#3u1!#4%TE!#4/89Q27!~c,!#425:fwf5O=!#42f!$0B-!#ki&Op+01QO4O4i2F3Ap8!sq$Fi2G3Ap!wo%Gi2H3Ap6!s3$Hi2I3Ap!#do$Ii2J3Ap!te%Ji2K3Ap3!s3$Ki2L3Ap!xL%Li2M3Ap!x_%Mi2N3Hol!tk$Ni2O3Hao!s3$O!$GW$n20010!s#$12!s/&i2P1H!sK$Pi2Q4Eout!s4$Q!sY=!sT'R3E!#{]%R!sS+1!sS;S2Lh!s2$S!sRET2Lp!s2$T!sREU2Lw!s2$U!sR?2!sR$V2HC!sR$Vi2W3_H!$%]$W!u`EX3_H!$;X$X!sSEY3_H!}+%Y!sSEZ3_H!$&x$Z!sSE[3_H!$<y$[!v7E\3_H!s3%\!sSE]2_!xs%]!vdE^3HKF!s3$^i2_3HIN!s`$_i2`4HOUT!s4$`!uDEa5Hstrm!s5$a!tqEb3HPB!s3$b!sSEc3HH!#AY$c!sSEd3HPV!s3$d!sSEe2HW!s2$e!sREf2HS!s2$f!sREg3Hs!{[%g!wIEh3HS!yy%hi2i2HR!s2$i!w:Ej2H!vb%j!sR'10!t3;k3HG!t#%ki2l2HM!s2$!#3d$?i2m3Hag!s3$mi2n3HDI!s3$ni2o2Fc!s2$oi2p1X!s1$pi2q2M'!s2$qi2r1!st%ri2s2m!{:%so").
Qed.

(** _tr_flush_bits from a walk whose sp is spc (inside the free window, with room for its 16-byte frame) *)
Definition Fbits6a (spc : Z) : franges := [(S, ds6_SIZE); (PB, PBL); (spc - FB_FRAME6a, FB_FRAME6a)].

Section Bits.
Hypothesis TFBITS : tr_flush_bits_run6a.

Lemma call_bits6a : forall regs m1 m X (ra' : word) (spc : Z),
  DI ROM mem S p zp ds sp K FR m1 m X -> AF m -> ret_ok ra' -> BINV PBL X -> ds_pending (tr_flush_bits X) <= PBL ->
  sp - K + FB_FRAME6a <= spc <= sp - FR ->
  getr regs 10 = zw S -> getr regs 1 = ra' -> getr regs 2 = zw spc ->
  exists R m',
    msteps s6a_segs (mkst regs ((waddr! AddrAU.f__tr_flush_bits) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ DI ROM mem S p zp ds sp K FR m1 m' (tr_flush_bits X) /\ AF m'
    /\ (forall r : reg, reg_in r FB_CLOB6a = false -> getr R r = getr regs r)
    /\ agree_out (Fbits6a spc) m m'.
Proof.
  intros regs m1 m X ra' spc HDI HAF Hret HBI Hroom Hspc P10 P1 P2.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof regions_amem as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (wf_lbs _ HWF) as Wlbs. unfold FB_FRAME6a in Hspc.
  pose proof HAF as (RTC & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & _). pose proof (proj1 RTC) as SB.
  apartF 0%nat 1%nat Ap01. apartF 0%nat 5%nat Ap05.
  assert (HLc : BRH (Fbits6a spc) S p PBL).
  { pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (Ap1 & Ap2 & Ap3 & _). unfold BRH, Fbits6a.
    split; [exact Ap1|]. split; [exact Ap2|]. split; [exact Ap3|]. unfold ds6_SIZE, dsl_SIZE.
    split; [apply sub_franges_here; lia|]. split; [apply sub_franges_here; lia|]. split; [apply sub_franges_here; lia|].
    apply sub_franges_later; apply sub_franges_here; lia. }
  assert (HCF : call_frame (Fbits6a spc) m S PB PBL spc FB_FRAME6a).
  { unfold call_frame, Fbits6a, FB_FRAME6a, dsl_SIZE. split; [lia|]. split.
    { do 2 apply sub_franges_later. apply sub_franges_here; lia. }
    split; [intros x Hx; apply MF; lia|]. split; lia. }
  destruct (TFBITS (Fbits6a spc) m m S p PBL X ra' regs spc HLc Hret
              (BR_self s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc _ (Fbits6a spc) _ _ _ _ _ _ HB)
              HBI Hroom (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH) SB H1 H5 A1 A5
              ltac:(lia) HCF ltac:(unfold FB_FRAME6a, HIGHMEM_LO in *; lia) ltac:(lia) P10 P1 P2)
    as (R & m' & Hms & HB' & Hfr). unfold A6A_TR_FLUSH_BITS in Hms. symex_pc_lit_in Hms.
  destruct (BR_back s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc
              (DeflKit6a.Fd S p zp ds sp K) (Fbits6a spc) mem S p PBL m m' X _ HB HB') as [HB2 Hag].
  { unfold Fbits6a, FB_FRAME6a. intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; unfold DeflKit6a.Fd, ZRF; cbn [in_franges];
      unfold ds6_SIZE, dsl_SIZE in *; lia. }
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & _ & _ & _ & HGR').
  assert (FG : forall x, in_franges (Fbits6a spc) x -> in_franges (DeflKit6a.GDo S p zp ds sp K FR (ds_strm X)) x).
  { unfold Fbits6a, FB_FRAME6a. intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; unfold DeflKit6a.GDo; cbn [in_franges];
      unfold ds6_SIZE, dsl_SIZE in *; lia. }
  exists R, m'. split; [exact Hms|]. split; [| split; [| split; [exact Hfr | exact Hag]]].
  - pose proof (tr_flush_bits_nobits X) as En. unfold ds_nobits, ds_sizes in En.
    injection En as Ew Ep Eh Est Esz1 Esz2 Esz3 _ _.
    split; [exact HB2|]. split; [| rewrite Esz1, Esz2, Esz3; exact (conj Ews (conj Ehs Elbs))].
    rewrite Ew, Ep, Eh, Est.
    eapply (RZ_agree _ _ _ _ _ _ _ _ _ _ _ HH m1 m m' _ _ _ _ (Fbits6a spc) HR Hag); try exact HGR'.
    + exact FG.
    + unfold Fbits6a, FB_FRAME6a. intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; [apply MS; exact Hx | apply MP; exact Hx | apply MF; lia].
    + apartF 1%nat 2%nat Ap12. apartF 2%nat 5%nat Ap25. apartF 0%nat 2%nat Ap02.
      unfold Fbits6a, FB_FRAME6a, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia.
    + apartF 1%nat 3%nat Ap13. apartF 3%nat 5%nat Ap35. apartF 0%nat 3%nat Ap03.
      unfold Fbits6a, FB_FRAME6a, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia.
    + apartF 1%nat 4%nat Ap14. apartF 4%nat 5%nat Ap45. apartF 0%nat 4%nat Ap04.
      unfold Fbits6a, FB_FRAME6a, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia.
    + apartF 1%nat 6%nat Ap16. apartF 5%nat 6%nat Ap56. apartF 0%nat 6%nat Ap06.
      unfold Fbits6a, FB_FRAME6a, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia.
    + apartF 1%nat 8%nat Ap18. apartF 5%nat 8%nat Ap58. apartF 0%nat 8%nat Ap08.
      unfold Fbits6a, FB_FRAME6a, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia.
    + apartF 1%nat 7%nat Ap17. apartF 5%nat 7%nat Ap57. apartF 0%nat 7%nat Ap07.
      unfold Fbits6a, FB_FRAME6a, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia.
  - eapply (AF_agree (Fbits6a spc) (ds_strm X) m m' HAF Hag FG). lia.
Qed.
End Bits.

(** __asan_memcpy(out + olen, pending_buf + pending_out, n), flush_pending's copy, from a walk whose sp is spc: the
    memory ends as memcpy's write of the n bytes, except inside the runtime's 4 KiB stack window below spc *)
Section AMem.
Hypothesis AMEMCPY : asan_memcpy_run6a.

Lemma call_amc6a : forall regs m1 m X (n : nat) (ra' : word) (spc : Z),
  DI ROM mem S p zp ds sp K FR m1 m X -> AF m -> ret_ok ra' ->
  0 <= ds_pending_out X -> ds_pending_out X + Z.of_nat n <= PBL ->
  Z.of_nat n <= cs_avail_out (ds_strm X) ->
  sp - K + AM_STK <= spc <= sp - FR ->
  getr regs 1 = ra' -> getr regs 2 = zw spc ->
  getr regs 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) ->
  getr regs 11 = zw (PB + ds_pending_out X) -> getr regs 12 = zw (Z.of_nat n) ->
  exists R m',
    msteps s6a_segs (mkst regs ((waddr! AddrAU.f___asan_memcpy) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ agree_out [(spc - AM_STK, AM_STK)]
         (wbytes m (zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))))
            (fbytes (arr_get (ds_pending_buf X)) (ds_pending_out X) n)) m'
    /\ getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 2 = zw spc
    /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr R r = getr regs r)
    /\ (forall x, m x <> None -> m' x <> None).
Proof.
  intros regs m1 m X n ra' spc HDI HAF Hret Hpo0 Hpo1 Hla Hspc P1 P2 P10 P11 P12.
  set (olen := Z.of_nat (length (cs_out_rev (ds_strm X)))) in *.
  set (bs := fbytes (arr_get (ds_pending_buf X)) (ds_pending_out X) n).
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)). pose proof HR as (_ & _ & _ & _ & _ & _ & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol). pose proof HM as (_ & _ & _ & MF & HGR).
  pose proof HB as (_ & _ & _ & Hpb & Epbl & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof regions_amem as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof HAF as (RTC & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & TB & HI & WW & WPB & WOUT & WIN).
  pose proof HR as (_ & _ & _ & _ & _ & _ & (_ & HRD & _) & _).
  pose proof (proj2 (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) m HRD) as HMI.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as M7. unfold ZRF in M7. cbn [nth fst snd] in M7.
  apartF 5%nat 7%nat Ap57. apartF 0%nat 7%nat Ap07. apartF 0%nat 5%nat Ap05.
  unfold amem_rng, SHB, HIGHMEM_LO in A0, A5, A7. unfold HIGHMEM_LO in HHI. unfold AM_STK in *.
  assert (HSW : stk_shz0 s6a_segs m spc 4096).
  { unfold stk_shz0 in *. eapply shz0_sub; [exact H8 | lia | lia | lia | lia]. }
  destruct (AMEMCPY m regs (OUTB + olen) (PB + ds_pending_out X) n bs ra' spc
              ltac:(subst bs; apply (cells_rdn s6a_segs m PB PBL); [exact Hpb | lia | lia | lia | lia])
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros x Hx; apply HGR; apply M7; lia)
              ltac:(intros Hn; split;
                      [ apply shz0_shz; [lia | lia | eapply shz0_sub; [exact H5 | lia | lia | lia | lia]]
                      | split; [apply H7; lia|]; split;
                        [ apply (asan_win_rwin m PB PBL); [exact WPB | lia | lia | lia | lia]
                        | apply (asan_win_rwin m OUTB (OLEN0 + AV0)); [exact WOUT | lia | lia | lia | lia] ] ])
              RTC HMI ltac:(unfold HIGHMEM_LO, AM_STK; lia) ltac:(lia) HSW ltac:(intros x Hx; apply MF; unfold AM_STK in Hx; lia)
              ltac:(unfold AM_STK; lia) ltac:(unfold AM_STK; lia) Hret P1 P2 P10 P11 P12)
    as (R & m' & Hms & R10 & R2 & Hfr & Hag & HSW' & HGR' & HMI').
  replace (zw AddrAU.f___asan_memcpy) with ((waddr! AddrAU.f___asan_memcpy) : word) in Hms by (apply bv_eq; reflexivity).
  (* the window's shadow is zero before (memcpy writes outside it) and after, so only the window changed *)
  assert (HSW0 : stk_shz0 s6a_segs (wbytes m (zw (OUTB + olen)) bs) spc 4096).
  { unfold stk_shz0 in *.
    assert (LB : Z.of_nat (length bs) = Z.of_nat n) by (subst bs; rewrite fbytes_length; reflexivity).
    assert (AGW : agree_out [(OUTB + olen, Z.of_nat (length bs))] m (wbytes m (zw (OUTB + olen)) bs)).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia]. }
    eapply shz0_agree; [exact AGW | | exact HSW].
    apply nogap_apart_shadow; [ | lia | lia | lia].
    intros x [Hx|[]]. unfold SHB, HIGHMEM_LO. lia. }
  exists R, m'. split; [exact Hms|]. split.
  - apply (stk_out_tighten _ _ spc 4096 Hag HSW0 HSW'); lia.
  - split; [exact R10|]. split; [exact R2|]. split; [exact Hfr|].
    intros x Hx. apply HGR'. exact Hx.
Qed.
End AMem.

End KitA.
End FXG.
