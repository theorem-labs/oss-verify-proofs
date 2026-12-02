(*             (claim                   , resumed on            's YES          ;     speed edition 3, SUPERSEDES
   111df9b1f7dc5a40d3e48711d5d5b466): proof only: the text-local lia override tries LiaFastL.flia_lin first (the
   arithmetic facts without the mod / div ones; it refuses a goal with a mod / div at once), the edition-2 override the
   fallback; the asan_memcpy destruct as `pose proof (..) as AMC` + one `specialize` per argument, word for word and in
   order, + `destruct AMC as <the same pattern>` (same-load variant rounds hdx4 / hdx5) *)
(*             (claim                   ;     speed edition 2, SUPERSEDES                                 ): proof only: the text-local lia
   override first tries lia over the arithmetic facts alone (LiaFastL.prune_arith_ctx), LiaFastL.lia_fast the
   fallback *)
(*             (claim                   ,            's          ;     speed edition, SUPERSEDES
                                   , the text of              ): proof only: LiaFastL step 3, text-local (     form) *)
(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                                               's removal of fb from the iexh_mret call was REVERTED (                    ; the placed InflHdExtA1's iexh_mret takes fb: build b7b3 rc 1). Nothing else changed from the port. *)
(*         (H3, inflate() on ASan, EXTRA with the header record,           ): EXTRA's head branch from the arm
   (+0x1ff0) to the join +0x2620 when bytes are taken, with the record H <> 0, the twin of          's
   J6U/InflHdExt4.exh_to1720: head->extra NULL (iexh_noc) or len >= extra_max (iexh_nom), the record untouched; or
   iexh_mc, __asan_memcpy (D6A/AsanCalleeFk6a.asan_memcpy_run6aFk_ok) of n input bytes into head->extra + len, and
   iexh_mret; the record is then J6U/InflHdExtM.ex_g's (hrepA6_memcpy).
   The memcpy's source window shadow is        's IAFP field fa_wsh_in (IAFP r11); until that lays it is the Section
   hypothesis WSHIN, of the same form.
   zlib 1.4 (                  , on       's 1.4 re-walk of InflHdExtA1): STATEMENT CHANGE of hext_mc (one citer,
   InflHdExtA4, mine): the frame-488 cell (S + 108) >> 3 where 1.3.1 had frame 504 = (S + 92) >> 3, the frame-504 cell
   (S + 56) >> 3 where 1.3.1 had getr R 1 = (S + 48) >> 3, the flags' second byte at S + 29 (was S + 25). The walk is
   from iex_A (+0x1f6c) to iex_P (+0x257c); iexh_mc stores left in frame 112 and a7 in frame 0 (was frames 240 / 16 /
   8), iexh_mret reloads from frames 416, 408, 448, 112, 456, 464, 480, 0. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC GzHeader InflateHead
  InflatePHead ZChkAdl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require AsanCalleeFk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbStk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_uwbodyF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Lv3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHcrcA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA4c. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdComA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdHcrcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExtA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExtA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdExtA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdExtA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzLibA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflGzHdA13.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflA_Check2 InflGzCom1 InflGzExtM InflHdExtM InflHdExt3 InflHdExt4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Ltac Stdlib.micromega.Lia.lia ::=
  first [ solve [LiaFastL.flia_lin] | solve [LiaFastL.prune_arith_ctx; LiaFastL.lia_fast] | LiaFastL.lia_fast ].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section HE.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation R0 := (ca_R0 v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation FK := (ca_FK v).
  Local Abbreviation CSP := (ca_CSP v). Local Abbreviation NF := (ca_NF v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).
  Local Abbreviation H := (ca_hd v).
  (*        's IAFP r11 field fa_wsh_in, until it lays *)
  Hypothesis WSHIN : forall P n, I0 <= P -> P + n <= I0 + NI -> 0 < n -> CalleeF6a.win_shad_rng RNG P n.

  (** a frame cell across __asan_memcpy's window below CSP *)
  Lemma cell_stkM : forall (M1 M2 : word -> option byte) a n x,
    agree_out (StackA.stk_out CSP Callee6a.AM_STK) M1 M2 -> FA <= a -> a + Z.of_nat n <= FA + 640 ->
    cell s6a_segs M1 a n x -> cell s6a_segs M2 a n x.
  Proof using C.
    intros M1 M2 a n x AG H1 H2 Cx.
    pose proof (ia_lay v C) as (HFA & _ & HFsp & _ & _ & _ & _ & AmF & _).
    pose proof (ia_am v C) as (Am_C & _).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3).
    pose proof (ia_d_fC v C) as DFC.
    eapply (cell_agree_out _ _ M1 M2); [exact AG | | lia | lia | exact Cx].
    intros y Hy Hin. unfold StackA.stk_out in Hin. cbn [in_franges] in Hin. unfold Callee6a.AM_STK, IA_CSTK in *.
    destruct Hin as [Hin|[Hin|[]]]; [lia|].
    assert (AmC' : amem_rng (CSP - 4096) 4096) by (unfold amem_rng in *; lia).
    exact (no_shadow_inS FA 640 (CSP - 4096) 4096 y AmF AmC' ltac:(lia) ltac:(lia) Hin).
  Qed.

  (** the head branch with the copy: iexh_mc, __asan_memcpy, iexh_mret, from the arm to +0x2620 *)
  Lemma hext_mc : forall (s : inflate_state) (c : icall) (r : iregs) (n0 fb : Z) (R : bvmap 5 word)
                         (M : word -> option byte) hb g l copy,
    H <> 0 -> hctxA v RNG hb g -> hrepA6 M H hb g -> ck_tabs_shz0 M ->
    LMEMA v (mkW s c (irset_next r n0)) M -> LFIXA v R -> LVARSA v (mkW s c r) R ->
    cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3) -> cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3) ->
    RGA v (mkW s c r) -> 0 <= is_length s < 2 ^ 32 ->
    0 <= fb < 256 -> cell s6a_segs M (S + 29) 1 fb -> fb = (is_flags s mod 2 ^ 32 / 256) mod 256 -> Z.land fb 4 <> 0 ->
    gzh_extra g = Some l -> wrap32 (gzh_extra_len g - is_length s) < gzh_extra_max g ->
    copy = InflGzExtM.ex_copy s r -> copy <> 0 ->
    exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw iex_A) M s6a_rom) (mkst R1 (zw iex_P) M1 s6a_rom)
      /\ exP v r copy R1 /\ LMEMA v (mkW s c (irset_next r n0)) M1
      /\ hrepA6 M1 H hb (InflHdExtM.ex_g s c r copy g)
      /\ MFRAMEAH v hb g (ir_put r) (ir_put r) M M1 /\ ck_tabs_shz0 M1
      /\ cell s6a_segs M1 (FA + 488) 8 ((S + 108) / 2 ^ 3) /\ cell s6a_segs M1 (FA + 504) 8 ((S + 56) / 2 ^ 3)
      /\ ZiHdKept.hrel g (InflHdExtM.ex_g s c r copy g).
  Proof using C FP WSHIN.
    intros s c r n0 fb R M hb g l copy HH0 HC HR TB HM HF HV C488 C504 RG Hlr Hfb C25 Efb FB1 Ex Hd0 Ecp Hc.
    set (r0 := irset_next r n0) in HM.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    clear DZS DZF.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof (la_sc _ _ _ HM) as Sc.
    pose proof (isl_head _ _ _ _ _ _ _ Sc) as C48. cbn [iset_head is_head w_s] in C48.
    pose proof (isl_length _ _ _ _ _ _ _ Sc) as C92. cbn [iset_head is_length w_s] in C92.
    assert (Hput : 0 <= ir_put r <= NO) by lia.
    assert (Hcp : 0 < copy <= ir_have r /\ copy <= is_length s)
      by (rewrite Ecp in Hc |- *; unfold InflGzExtM.ex_copy in *; destruct (Z.ltb_spec (ir_have r) (is_length s)); lia).
    (* ---- the record: the struct, the extra buffer ---- *)
    pose proof HR as (Hh0 & Hhal & Hh80 & Himg & Ham & Hmap & ZH & _ & _ & _ & _ & Cext & Cxl & Cxm & _ & _ & _ & _ & _ & _
                      & _ & Rxl & Rxm & _ & _ & _ & _ & _ & _ & _ & Bx & _ & _).
    rewrite Ex in Cext, Bx. cbn [optrA] in Cext.
    pose proof Bx as Bx0. cbn [obufA] in Bx0. destruct Bx0 as (Bp0 & Bp1 & Bp2 & Bp3 & Bp4 & Bp5 & Bp6 & Bp7 & Bp8 & Bp9).
    pose proof HC as (HD & Sx & _ & _ & Fx & _ & _ & _ & _ & _ & RH & RHs & Ox & _).
    rewrite Ex in Sx, Fx, Ox. cbn [obuf_fitA obuf_rngA] in Fx, Ox. unfold sep in Sx.
    set (p := hba_x hb) in *. set (xlen := gzh_extra_len g) in *. set (xmax := gzh_extra_max g) in *.
    set (len := is_length s) in *.
    assert (H47 : H + 80 <= 2 ^ 47) by (clear - Ham; unfold amem_rng, SHB, HIGHMEM_LO in Ham; lia).
    assert (RHs' : rng RNG (H / 2 ^ 3 + 2147450880) 10).
    { rewrite (nshz8S H 80 ltac:(lia) Hhal ltac:(lia) ltac:(reflexivity)) in RHs. rewrite ShadowSym.shadow_of_div in RHs.
      exact RHs. }
    assert (Hl0 : 0 < zlength l) by (unfold wrap32 in Hd0; pose proof (Z.land_nonneg (xlen - len) 4294967295); lia).
    destruct (Ox Hl0) as (RB & RW).
    specialize (Bp8 Hl0). specialize (Bp9 Hl0).
    set (d := (xlen - len) mod 2 ^ 32).
    assert (Ed : wrap32 (xlen - len) = d)
      by (unfold wrap32, d; change 4294967295 with (Z.ones 32); apply Z.land_ones; lia).
    rewrite Ed in Hd0.
    assert (Hd : 0 <= d < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    set (n := if xmax <? d + copy then xmax - d else copy).
    assert (En : InflHdExtM.ex_n s copy g = n).
    { unfold InflHdExtM.ex_n. fold len xlen xmax. rewrite Ed. rewrite (wrap32_id (d + copy)) by lia. reflexivity. }
    assert (Hn : 0 < n <= copy /\ d + n <= xmax) by (unfold n; destruct (Z.ltb_spec xmax (d + copy)); lia).
    (* ---- the walk to the call ---- *)
    assert (W0 : forall y : word, FA <= bv_unsigned y < FA + 8 -> M y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    assert (W112 : forall y : word, FA + 112 <= bv_unsigned y < FA + 120 -> M y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    pose proof (iexh_mc M R FA S ZP fb) as W. iaA_feed W. specialize (W H). iaA_feed W.
    specialize (W (ir_have r) len copy p xlen xmax (ir_left r) (I0 + ir_next r) d n). iaA_feed W.
    destruct W as (R1 & MS1 & B1 & B10 & B11 & B12 & B17 & B23 & B22 & Fr1).
    set (M1 := wbytes (wbytes M (zw (FA + 112)) (Z_to_le_bytes 8 (ir_left r)))
                      (zw FA) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3 + 2147450880))) in MS1.
    pose proof (lmemA_tmp v C (mkW s c r0) M 112 (ir_left r) HM ltac:(lia) ltac:(lia)
                  ltac:(cbn [w_r ir_put r0 irset_next]; lia)) as HM1a.
    pose proof (lmemA_tmp v C (mkW s c r0) _ 0 ((S + 108) / 2 ^ 3 + 2147450880) HM1a ltac:(lia) ltac:(lia)
                  ltac:(cbn [w_r ir_put r0 irset_next]; lia)) as HM1. rewrite Z.add_0_r in HM1. fold M1 in HM1.
    assert (AG1 : agree_out [(FA, 8); (FA + 112, 8)] M M1).
    { unfold M1. apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
      - apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
        intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia.
      - intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia. }
    assert (MF1 : MFRAMEA0 v (ir_put r) (ir_put r) M M1).
    { unfold M1. apply (mfa0_F v C); [| lia | rewrite length_Z_to_le_bytes'; cbn; lia].
      apply (mfa0_F v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia]. }
    pose proof (hrepA6_mframeA v C RNG hb g (ir_put r) (ir_put r) M M1 HC HR ltac:(lia) ltac:(lia)
                  (MFRAMEA_of0 v _ _ _ _ MF1)) as HR1.
    pose proof (hrepA6_obufs M1 H hb g HR1) as (Bx1 & _ & _). rewrite Ex in Bx1.
    pose proof Bx1 as Bx10. cbn [obufA] in Bx10. destruct Bx10 as (_ & _ & _ & _ & _ & _ & _ & Bq7 & Bq8 & Bq9).
    specialize (Bq8 Hl0). specialize (Bq9 Hl0).
    assert (TB1 : ck_tabs_shz0 M1).
    { apply (ck_tabs_client M M1 [(FA, 8); (FA + 112, 8)]); [| exact AG1 | exact TB].
      intros y Hy. exists FA, 640. cbn [in_franges] in Hy. split; [exact AmF | lia]. }
    (* ---- __asan_memcpy(p + d, I0 + next, n) ---- *)
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rn' & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_I & Am_P & _).
    assert (Hm8 : CSP mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (H16 : 16384 <= CSP) by (unfold IA_CSTK, HIGHMEM_LO in *; lia).
    pose proof (la_sh _ _ _ HM1) as (_ & _ & Zi1 & _ & _ & _ & _ & _ & _ & Stk1). specialize (Zi1 ltac:(lia)).
    pose proof (la_awin _ _ _ HM1) as (_ & AWI & _). specialize (AWI ltac:(lia)).
    set (bs := InflMem.cbytes (arr_get (ic_input c)) (ir_next r) (Z.to_nat n)).
    assert (Hlen : length bs = Z.to_nat n) by (apply InflMem.cbytes_length).
    assert (HnL : Z.of_nat (length bs) = n) by (rewrite Hlen; lia).
    assert (Hrdn : rdn s6a_segs M1 (zw (I0 + ir_next r)) (length bs) = Some bs).
    { rewrite Hlen. apply (InflMem.cells_rdn_bytes s6a_segs M1 I0 NI _ (ir_next r) (Z.to_nat n) (la_in _ _ _ HM1)); lia. }
    pose proof (ia_d_sI v C) as DIC.
    assert (DPS : I0 + ir_next r + n <= CSP - 4096 \/ CSP <= I0 + ir_next r).
    { destruct (Z_le_gt_dec (I0 + ir_next r + n) (CSP - 4096)) as [L|L]; [left; exact L | right].
      destruct (Z_le_gt_dec CSP (I0 + ir_next r)) as [L'|L']; [exact L'|exfalso].
      destruct (DIC (Z.max (I0 + ir_next r) (CSP - 4096)) ltac:(unfold IA_CSTK; lia)) as (N1 & _). unfold IA_CSTK in N1. lia. }
    (* the buffer's bytes: apart from the input, below CS *)
    assert (BI : p + d + n <= I0 \/ I0 + NI <= p + d).
    { exact (hc_apart (p + d) n I0 (I0 + NI) ltac:(lia) ltac:(lia)
               (fun x Hx => proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (HD x ltac:(right; left; cbn [obuf_inA]; rewrite Ex;
                                                                                 cbn [obuf_inA]; unfold zlength in *; lia))))))))). }
    assert (BCS : p + zlength l <= CS).
    { destruct (HD (p + zlength l - 1) ltac:(right; left; rewrite Ex; cbn [obuf_inA]; lia))
        as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L). lia. }
    pose proof (AsanCalleeFk6a.asan_memcpy_run6aFk_ok RNG M1 R1 (p + d) (I0 + ir_next r) (Z.to_nat n) bs (zw iexh_RM) CSP) as AMC.
    specialize (AMC ltac:(rewrite <- Hlen; exact Hrdn)).
    specialize (AMC ltac:(lia)).
    specialize (AMC ltac:(rewrite Z2Nat.id by lia; lia)).
    specialize (AMC ltac:(lia)).
    specialize (AMC ltac:(rewrite Z2Nat.id by lia; lia)).
    specialize (AMC ltac:(rewrite Z2Nat.id by lia; lia)).
    specialize (AMC ltac:(rewrite Z2Nat.id by lia; intros y Hy; apply Bq7; lia)).
    specialize (AMC ltac:(rewrite Z2Nat.id by lia; intros _;
                      split; [exact (IbStk6a.shz_sub M1 I0 NI (I0 + ir_next r) n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                                                     ltac:(lia) Zi1)|];
                      split; [exact (IbStk6a.shz_sub M1 p (zlength l) (p + d) n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                                                     ltac:(unfold IA_CSTK in *; lia) Bq9)|];
                      split; [exact (IbStk6a.asan_win_sub M1 I0 NI (I0 + ir_next r) n ltac:(lia) ltac:(lia) ltac:(lia) AWI)|];
                      exact (IbStk6a.asan_win_sub M1 p (zlength l) (p + d) n ltac:(lia) ltac:(lia) ltac:(lia) Bq8))).
    specialize (AMC (la_rt _ _ _ HM1)).
    specialize (AMC (la_inv _ _ _ HM1)).
    specialize (AMC ltac:(unfold Callee6a.AM_STK, IA_CSTK, HIGHMEM_LO in *; lia)).
    specialize (AMC ltac:(lia)).
    specialize (AMC ltac:(unfold Callee6a.AM_STK; exact (proj2 (stkk_split M1 CSP 512 Hm8 H16 ltac:(lia) Stk1)))).
    specialize (AMC ltac:(intros y Hy; apply (la_map_cs _ _ _ HM1); unfold Callee6a.AM_STK, IA_CSTK in *; lia)).
    specialize (AMC ltac:(rewrite Z2Nat.id by lia; unfold Callee6a.AM_STK, IA_CSTK in *; lia)).
    specialize (AMC ltac:(rewrite Z2Nat.id by lia; unfold Callee6a.AM_STK; exact DPS)).
    specialize (AMC ltac:(apply ret_ok_even; reflexivity)).
    specialize (AMC ltac:(change (reg_get R1 1) with (getr R1 1); exact B1)).
    specialize (AMC ltac:(change (reg_get R1 2) with (getr R1 2); iaA_keepr; exact F2)).
    specialize (AMC ltac:(change (reg_get R1 10) with (getr R1 10); exact B10)).
    specialize (AMC ltac:(change (reg_get R1 11) with (getr R1 11); exact B11)).
    specialize (AMC ltac:(change (reg_get R1 12) with (getr R1 12); rewrite Z2Nat.id by lia; exact B12)).
    specialize (AMC Rimg).
    specialize (AMC ltac:(eapply rng_sub; [exact Rcs | unfold Callee6a.AM_STK, IA_CSTK in *; lia
                                      | unfold Callee6a.AM_STK, IA_CSTK in *; lia])).
    specialize (AMC ltac:(rewrite Z2Nat.id by lia; eapply rng_sub; [exact (ia_fpI v RNG FP C) | lia | lia])).
    specialize (AMC ltac:(rewrite Z2Nat.id by lia; eapply rng_sub; [exact RB | lia | lia])).
    specialize (AMC ltac:(rewrite Z2Nat.id by lia; intros _;
                      split; [exact (WSHIN (I0 + ir_next r) n ltac:(lia) ltac:(lia) ltac:(lia))|];
                      exact (A_uwbodyF.win_shad_rng_sub RNG p (zlength l) (p + d) n RW ltac:(lia) ltac:(lia) ltac:(lia)
                                                         ltac:(lia)))).
    destruct AMC as (R2 & M2 & MS2 & A10 & A2 & Fr2 & AG2 & STK2 & GR2 & INV2).
    set (Mw := wbytes M1 (zw (p + d)) bs) in AG2.
    (* ---- the record, LMEMA and the frame after the copy ---- *)
    assert (Hbs : bZ bs = arr_slice (ic_input c) (ir_next r) n).
    { unfold bs. pose proof (InflA_Check2.bZ_cbytes (ic_input c) (ir_next r) (Z.to_nat n)) as K.
      rewrite Z2Nat.id in K by lia. exact (K ltac:(intros i Hi; apply Rin; lia)). }
    set (g' := gzh_set_extra g (Some (buf_upd l d (bZ bs)))).
    assert (Eg : InflHdExtM.ex_g s c r copy g = g').
    { rewrite (InflHdExt3.exh_g_call s c r copy g l Ex ltac:(fold xlen xmax len; rewrite Ed; lia)).
      fold xlen len. rewrite Ed, En, <- Hbs. reflexivity. }
    rewrite Eg.
    assert (Lup : length (buf_upd l d (bZ bs)) = length l)
      by (unfold buf_upd; apply InflHdExt3.exh_upd_len; unfold bZ; rewrite length_map; unfold zlength in *; lia).
    pose proof (hctxA_setx v RNG hb g l (buf_upd l d (bZ bs)) Ex Lup HC) as HC'. fold g' in HC'.
    pose proof (hrepA6_memcpy v RNG hb g M1 l d bs HC HR1 Ex ltac:(lia) ltac:(lia)) as HRw. fold p Mw g' in HRw.
    assert (HMw : LMEMA v (mkW s c r0) Mw).
    { apply (lmemA_hfp v C RNG (mkW s c r0) hb g M1 (p + d) bs HM1 HC HR1); [| | lia | lia | cbn [w_r ir_put r0 irset_next]; lia].
      - intros x Hx. right; left. rewrite Ex. cbn [obuf_inA]. unfold zlength in *. lia.
      - intros x Hx. apply Bq7. lia. }
    assert (GRw : forall x : word, Mw x <> None -> M2 x <> None).
    { intros x Hx. destruct (in_franges_dec (StackA.stk_out CSP Callee6a.AM_STK) (bv_unsigned x)) as [Hin | Hout].
      - apply GR2. destruct (Z_lt_le_dec (bv_unsigned x) (p + d)) as [Lx|Lx];
          [| destruct (Z_lt_le_dec (bv_unsigned x) (p + d + n)) as [Ux|Ux]].
        + unfold Mw in Hx. rewrite wbytes_inside in Hx; [exact Hx | lia | lia | lia].
        + apply Bq7. lia.
        + unfold Mw in Hx. rewrite wbytes_inside in Hx; [exact Hx | lia | lia | lia].
      - rewrite (AG2 x Hout). exact Hx. }
    assert (HM2 : LMEMA v (mkW s c r0) M2)
      by (apply (lmemA_stk v (mkW s c r0) Mw M2 512 C HMw ltac:(lia) AG2 GRw INV2 STK2); cbn [w_r ir_put r0 irset_next]; lia).
    assert (MF2 : MFRAMEA0 v (ir_put r) (ir_put r) Mw M2)
      by (apply (mfa0_stk v C _ Mw Mw M2 512); [apply mfa0_refl | lia | exact AG2 | exact GRw]).
    pose proof (hrepA6_mframeA v C RNG hb g' (ir_put r) (ir_put r) Mw M2 HC' HRw ltac:(lia) ltac:(lia)
                  (MFRAMEA_of0 v _ _ _ _ MF2)) as HR2.
    (* ---- __asan_memcpy's return: the reloads ---- *)
    pose proof (ia_fs v _ M2 416 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as D416.
    pose proof (ia_fs v _ M2 408 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as D408.
    pose proof (ia_fs v _ M2 448 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as D448.
    rewrite ShadowSym.shadow_of_div in D448. unfold SHB in D448.
    pose proof (ia_fs v _ M2 456 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as D456.
    pose proof (ia_fs v _ M2 464 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as D464.
    pose proof (ia_fs v _ M2 480 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as D480.
    assert (AGw : agree_out [(p + d, n)] M1 Mw).
    { unfold Mw. apply agree_out_wbytes; [apply agree_out_refl | lia | lia |]. intros y Hy. cbn [in_franges]. lia. }
    assert (DFb : forall a k, FA <= a -> a + k <= FA + 640 -> disj_franges [(p + d, n)] a k).
    { intros a k Ka1 Ka2 y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      destruct (HD y ltac:(right; left; rewrite Ex; cbn [obuf_inA]; unfold zlength in *; lia)) as (N1 & _).
      pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *. apply N1. lia. }
    assert (Ccell : forall a k x, FA <= a -> a + Z.of_nat k <= FA + 640 -> cell s6a_segs M1 a k x -> cell s6a_segs M2 a k x).
    { intros a k x Ka1 Ka2 Cx. apply (cell_stkM Mw M2 a k x AG2); [lia | lia |].
      eapply (cell_agree_out _ _ M1 Mw); [exact AGw | apply DFb; lia | lia | lia | exact Cx]. }
    assert (C112w : cell s6a_segs M1 (FA + 112) 8 (ir_left r)).
    { unfold M1. apply cell_write_other; [apply cell_write_same | ..];
        first [lia | (rewrite length_Z_to_le_bytes'; cbn; lia) | cbn; lia]. }
    assert (C0w : cell s6a_segs M1 FA 8 ((S + 108) / 2 ^ 3 + 2147450880))
      by (unfold M1; apply cell_write_same; [lia | cbn; lia]).
    assert (C488w : cell s6a_segs M1 (FA + 488) 8 ((S + 108) / 2 ^ 3)).
    { eapply (cell_agree_out _ _ M M1); [exact AG1 | | lia | lia | exact C488].
      intros y Hy Hin. cbn [in_franges] in Hin. lia. }
    assert (C504w : cell s6a_segs M1 (FA + 504) 8 ((S + 56) / 2 ^ 3)).
    { eapply (cell_agree_out _ _ M M1); [exact AG1 | | lia | lia | exact C504].
      intros y Hy Hin. cbn [in_franges] in Hin. lia. }
    pose proof (Ccell (FA + 112) 8%nat _ ltac:(lia) ltac:(cbn; lia) C112w) as D112.
    pose proof (Ccell FA 8%nat _ ltac:(lia) ltac:(cbn; lia) C0w) as D0.
    pose proof (Ccell (FA + 488) 8%nat _ ltac:(lia) ltac:(cbn; lia) C488w) as D488.
    pose proof (Ccell (FA + 504) 8%nat _ ltac:(lia) ltac:(cbn; lia) C504w) as D504.
    pose proof (la_sh _ _ _ HM2) as (Zs2 & Zz2 & _).
    pose proof (ia_FK v C) as CFK.
    (* flags' second byte at M2, from the state LMEMA keeps there *)
    assert (C25b : cell s6a_segs M2 (S + 29) 1 fb).
    { pose proof (isl_flags _ _ _ _ _ _ _ (la_sc _ _ _ HM2)) as CF2. cbn [iset_head is_flags w_s] in CF2.
      assert (CF32 : cell s6a_segs M2 (S + 28) 4 (is_flags s mod 2 ^ 32)).
      { apply (cell_mod s6a_segs M2 _ 4 (is_flags s)); [exact CF2|]. change (8 * Z.of_nat 4) with 32.
        apply Z.mod_mod. lia. }
      replace (S + 29) with (S + 28 + 1) by lia. rewrite Efb.
      apply (cell_mod s6a_segs M2 _ 1 (is_flags s mod 2 ^ 32 / 256)); [exact (cell_b1A _ _ _ CF32)|].
      change (2 ^ (8 * Z.of_nat 1)) with 256. apply Z.mod_mod. lia. }
    pose proof (iexh_mret M2 R2 FA S ZP fb) as W. iaA_feed W. specialize (W H). iaA_feed W.
    specialize (W (ir_left r) FK). iaA_feed W.
    destruct W as (R3 & MS3 & E10 & E1 & E30 & E29 & E28 & E31 & E7 & E17 & Fr3).
    exists R3, M2. split; [eapply mstepsF_trans; [exact MS1|]; eapply mstepsF_trans; [exact MS2 | exact MS3]|].
    split.
    { unfold exP, LFIXCA. repeat match goal with |- _ /\ _ => split end;
        first [ assumption | (iaA_keepr; assumption) | (iaA_keepr; rewrite A2; reflexivity)
              | match goal with |- ?G => idtac "XPM" G end ]. }
    split; [exact HM2|]. split; [exact HR2|].
    split.
    { apply (MFRAMEAH_trans v hb g g _ (ir_put r) _ M Mw M2); [| exact (MFRAMEAH_of v hb g _ _ _ _ (MFRAMEA_of0 v _ _ _ _ MF2))
                                                         | intros x Hx; exact Hx].
      apply (MFRAMEAH_trans v hb g g _ (ir_put r) _ M M1 Mw);
        [exact (MFRAMEAH_of v hb g _ _ _ _ (MFRAMEA_of0 v _ _ _ _ MF1)) | | intros x Hx; exact Hx].
      unfold Mw. apply (mfah_wb v hb g _ M1 M1); [exact (MFRAMEAH_of v hb g _ _ _ _ (mfA_refl v _ M1)) | | lia | lia].
      intros x Hx. right. right; left. rewrite Ex. cbn [obuf_inA]. unfold zlength in *. lia. }
    split.
    { assert (TBw : ck_tabs_shz0 Mw).
      { apply (ck_tabs_client M1 Mw [(p + d, n)]); [| exact AGw | exact TB1].
        intros y Hy. exists p, (zlength l). cbn [in_franges] in Hy. split; [exact Bp4 | lia]. }
      apply (InflGzHdA13.ck_tabs_agreeA v C Mw M2 (StackA.stk_out CSP Callee6a.AM_STK)); [| exact AG2 | exact TBw].
      intros y Hy. right; right; right; right. exact (stkk_out_sub CSP 512 y Hm8 H16 ltac:(lia) Hy). }
    split; [exact D488|]. split; [exact D504|].
    (* the buffer keeps its length *)
    unfold g', ZiHdKept.hrel. clear - Ex Lup. destruct g as [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd].
    cbn [gzh_extra gzh_set_extra gzh_name gzh_comment gzh_extra_max gzh_name_max gzh_comm_max] in *. subst gx.
    split; [exists l; split; [reflexivity | left; exact Lup]|].
    split; [apply ZiHdKept.bk_refl|]. split; [apply ZiHdKept.bk_refl|]. split; [reflexivity|]. split; reflexivity.
  Qed.
End HE.
End FXG.
