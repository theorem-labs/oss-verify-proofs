(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                + Tab7p: TABLE's order loop over the
   walk's relation. IBMEM across TABLE's state stores (the counters at state + 128 .. 152 that IBMEM does not read, and
   lens[i] through IbMem6a.ibmem_sstore), the loop head's relation (olr, at +0x618), one trip (ol_body on IbA_Tab4a's
   walks; ol_step_a: bits >= 3; ol_step_b: a byte off next first; ol_call: in() with no input), and the loop
   (tab_oloop) against lenlens_while1. ASan's loop reads have and ncode from the state each trip (s11 = &have,
   s4 = &ncode), with their shadow bytes' addresses in s6 / s3 and order[]'s base in s9; left stays in frame 400. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a IbA_TabFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbPull6a IbIn6a IbA_Tab0a IbA_TabMa IbA_TabM2a IbA_TabM3a IbA_Tab1a IbA_Tab2a IbA_Tab3a IbA_Tab4a IbA_Tab8a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_IbA_Tab9a () := KReplay.lz_vm "#$b`C<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr24J6BA6IbFp6a;fp_frame472C9!s~ULibA5ExecF3rng!thh7IbCtx6a5fa_of!syqbc_spK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!x;o4fp_S!vOp4bc!sxj!tq&6fp_shSC56Stdlib6ZArith6BinInt1Z3add!sC=div!sC=pow!txo5fp_ZP!z=t!syj!ts&7!vm$!szq5fp_C!uouC!uov!szq9fp_nfslot!ustNF!usu!szj9IbA_TabFp8fp_order!s~r:!t}$!t$m!#4K'ibstI!#7s>0C4ELinuxProcessSemantics5Riscv7Prelude5bvma!#8e>N02I45stdpp9bitvector;definitions2bv00!tY,4Init9Datatypes6option00C>!vwn9a3FXG6TabMem3olr!#5q;2ltC:!tHT8ZlibSpec6zmodel<InflateState7ir_bits!s~s3w_r!szf7InfBack3b_w!#@eU7DslSpec8ZArmsGen7ib_instI!srf8ib_outst00C!yH15Logic3notI!s?72eq00!x7whave!#AK?1!t^83and00I!#6&oIBMEM00!#7#pIBFIX!#5'o8a7IBVARS3!~1}6tcell!|pws!{yV2E16MemRel4cell!vlc3D6A6Segs6a8s6a_segsK!#6>:3nat!#HB-!sE71!|#wleft!#7Z}tf!#7Z>e!#;spbc_W!vBs6ir_putC8!s}UPropExec4getrK!#<KC1K!#4064True01!{5Y:SymEx2Expr2zw!w3p8IB_ORDER!xM<6shiftr!zsus_have!s~s8is_ncode!#9uwold!s~f6ZIface7arr_ge!#A$s8ic_input!#77uc!vuwnex!#?-:x00I!#[3_7mstepsF00!~Z`mkst!#=-o2a5tab_O!#:=m7s6a_rom!#IT;4bool00!#W?<ltb!u[p3!u[%X!#4ao9ib_mframe!#HMm6bset_w!utpMa5ll1_!#7WkMem6a5pull1!#N]~lx!#VSqx_sp!syp7IB_SAVE!#:R<modulo!#?}qx!#c9q5bx!#Yej!sy'6IB_NFR!tutamC;!sya7LayoutA8amem_rng!#44<sub!v3qbc_CSP!zAtCSTK!w0rc_WN!urtINP!szv!tvuNIN!vmt!tur9IB_LEN!#TSj!s}':IB_DISTFIX!|vdShadowA7A_SHGOT!svpVA!#3ap<fa_of_bounds!}Vqbx_d_fN!#E,8or!#]h95proj2!tXvs!#sO<>pow_pos_nonnegI!#PM<!#C@<:pow!sf&C4!sJ&9micromega9SatDivModCZ_div!sP&!sWJmod!sW1!#X,;4list01I!sw5:ZM!s1';!u1%!vu$!#hX=!sr%0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F7!sJF5!sJF4K!ulL!te77EnvRing5PExpr!wj8!st13Op203K!v?A1!smI5!t_E3!sIE1!t[<!#pL&2!x]<8B!v;&!sH6!|2-CZ!sT$Checker_soundK!#k/:!t^=!#OV$1!t:A=!t:0!sR6!{|&4f!zg5!#63%False!#j%i6IbIn6a6ptw_iv!|#<:comparison!#5m=7!sL%e!{>F6!#;oj3SHB!#@UsR!#p\us_nlen!#_fwdis!#h\}:tab_in_rng!w{lshz!w{p8bm_inrn!#;sB!#5W6!#;s:!#6'D5Psatz06!sOK!tLO!#7tE!#9ZF!#6_E4!|Mrm_in!#sN_5cells!#9ZH1!#R6<mul!#EK76eq_in!$8[<7mul_0_!#q8<7add!sG$!#n[?;bv_unsigned!{Rtmap_!#N%h!#ar+!~F$o_byt!#sgp7bm_nex!#fNp3a6tab_OB!#h5U7CatExec6wbytes!$2%:?!s<26BvBase=Z_to_le_!sc&!xr?4BvWf!{rY9!#t3$Tac6reg_in!#?]A2!v}p9a:pull1_val!#P8kMem6a;ibmem_!#e,$!}U78!}U%_rI!#;qq2iw00!#C]73and!#x{Z!#4b%@cell_write_othe!#3D<6of_nat!#BI;3na!$1w4!#Fs,length!{]^D!sh%_!{-1!#>}{5tfr_w!$#Gswset_rK!s}r5iregs!$+bg!#yl%6wrap32!swr64!swm5shl!svh!vh3_in!$,-vo!#|Xt6ir_re!#:@p9a8b_w_bse!#Hj}7ol_bodyI!#wAl3bst!#Pki!u%,<!#x>$_twice!#Sa9x!#7%W!$#b,=!$#b%_tran!#:TkLib6a?!#{K'!t'&!#Lwi9s!s-$_of!sxk4nshz!#8lVStoreOk<!#AK$_grow!$=e`=!sp&inside!#;V24Znat5Nat2Z9i!#ec&".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* g-residue's IbA_Type4a tactics: a frame slot; the frame of a store chain (reflexivity before lia) *)
Ltac tb_fs := eapply ib_fslot; [eassumption | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])].
(*      (        ): lia_nd inline (              / A08 kit step 3); the plain lia stays as the fallback *)
Ltac tb_zl := cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
  first [ (repeat match goal with H : _ \/ _ |- _ => clear H end; lia) | lia ].
Ltac tb_mf :=
  split; [intros ? ?; repeat apply wbytes_grows; assumption|];
  intros ? ? ? ? ? ? ? ? ?; rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; first [reflexivity | tb_zl].
Ltac tb_len := rewrite ?length_Z_to_le_bytes; tb_zl.

Lemma bits3_mod : forall h, 0 <= h -> wrap16 (BITSv h 3) = h mod 2 ^ 3.
Proof.
  intros h Hh. unfold BITSv. change (zmask 3) with (Z.ones 3). rewrite tb_land_wrap32_ones by lia.
  unfold wrap16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  apply Z.mod_small. pose proof (Z.mod_pos_bound h (2 ^ 3) ltac:(lia)). lia.
Qed.

Lemma bset_w_self : forall (b : ibst), bset_w b (b_w b) = b.
Proof. intros [w i o]. reflexivity. Qed.
Lemma bset_w_twice : forall (b : ibst) (x y : iw), bset_w (bset_w b x) y = bset_w b y.
Proof. intros [w i o] x y. reflexivity. Qed.
Lemma b_w_bset : forall (b : ibst) (x : iw), b_w (bset_w b x) = x.
Proof. intros [w i o] x. reflexivity. Qed.

(** one PULLBYTE's values (bits <= 56, so hold + byte << bits stays below 2^64) *)
Lemma pull1_vals : forall w, 0 <= ir_bits (w_r w) <= 56 -> 0 <= ir_hold (w_r w) < 2 ^ ir_bits (w_r w) ->
  0 <= arr_get (ic_input (w_c w)) (ir_next (w_r w)) < 256 -> 0 < ir_have (w_r w) < 2 ^ 31 ->
  ir_hold (w_r (pull1 w)) = ir_hold (w_r w) + arr_get (ic_input (w_c w)) (ir_next (w_r w)) * 2 ^ ir_bits (w_r w)
  /\ ir_bits (w_r (pull1 w)) = ir_bits (w_r w) + 8 /\ ir_have (w_r (pull1 w)) = ir_have (w_r w) - 1
  /\ 0 <= ir_hold (w_r (pull1 w)) < 2 ^ ir_bits (w_r (pull1 w)).
Proof.
  intros w Hb Hh Hby Hv.
  assert (P0 : 0 < 2 ^ ir_bits (w_r w)) by (apply Z.pow_pos_nonneg; lia).
  assert (P56 : 2 ^ ir_bits (w_r w) <= 2 ^ 56) by (apply Z.pow_le_mono_r; lia).
  assert (Ph : ir_hold (w_r (pull1 w))
               = ir_hold (w_r w) + arr_get (ic_input (w_c w)) (ir_next (w_r w)) * 2 ^ ir_bits (w_r w)).
  { unfold pull1. cbn [w_r wset_r ir_hold]. unfold shl64. rewrite Z.shiftl_mul_pow2 by lia.
    rewrite (wrap64_id (_ * _)) by nia. apply wrap64_id. nia. }
  assert (Pb : ir_bits (w_r (pull1 w)) = ir_bits (w_r w) + 8)
    by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; lia).
  assert (Pv : ir_have (w_r (pull1 w)) = ir_have (w_r w) - 1)
    by (unfold pull1; cbn [w_r wset_r ir_have]; apply wrap32_id; lia).
  split; [exact Ph|]. split; [exact Pb|]. split; [exact Pv|].
  rewrite Ph, Pb. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256. nia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section TabMem.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v).

  (** IBMEM's state block facts across TABLE's stores *)
  Lemma ibarrs_lens : forall (s : inflate_state) (M : word -> option byte) (i x : Z),
    0 < S -> S + 7176 < 2 ^ 63 -> 0 <= i < 320 -> 0 <= x < 65536 -> ibarrs v s M ->
    ibarrs v (iset_lens s (arr_set (is_lens s) i x)) (wbytes M (zw (S + 168 + 2 * i)) (Z_to_le_bytes 2 x)).
  Proof.
    intros s M i x HS HS2 Hi Hx (L1 & L2 & L3 & Cl & Cw & Cc & B1 & B2 & B3 & Cn & Cs).
    unfold ibarrs. cbn [is_lens is_work is_codes is_wnext is_sane iset_lens].
    split; [rewrite arr_len_set; exact L1|]. split; [exact L2|]. split; [exact L3|].
    split.
    { intros j Hj. pose proof (cells_write_cell s6a_segs M (S + 168) 2 2 320 (arr_get (is_lens s)) i x Cl
                                 ltac:(cbn; lia) Hi ltac:(lia) ltac:(lia) j Hj) as Cj.
      cbv beta in Cj. destruct (Z.eqb_spec j i) as [->|Hne].
      - rewrite arr_get_set_same by lia. exact Cj.
      - rewrite arr_get_set_other by lia. exact Cj. }
    split; [apply cells_write_other; [exact Cw | cbn; lia | lia | lia | lia | rewrite length_Z_to_le_bytes; lia
                                      | rewrite length_Z_to_le_bytes; lia]|].
    split; [apply cells_write_other; [exact Cc | cbn; lia | lia | lia | lia | rewrite length_Z_to_le_bytes; lia
                                      | rewrite length_Z_to_le_bytes; lia]|].
    split.
    { intros j Hj. destruct (Z.eqb_spec j i) as [->|Hne].
      - rewrite arr_get_set_same by lia. exact Hx.
      - rewrite arr_get_set_other by lia. exact (B1 j Hj). }
    split; [exact B2|]. split; [exact B3|].
    split; [apply cell_write_other; [exact Cn | lia | cbn; lia | lia | rewrite length_Z_to_le_bytes; lia
                                     | rewrite length_Z_to_le_bytes; cbn; lia]|].
    apply cell_write_other; [exact Cs | lia | cbn; lia | lia | rewrite length_Z_to_le_bytes; lia
                            | rewrite length_Z_to_le_bytes; cbn; lia].
  Qed.

  (* a store into [S + 144, S + 168) (ncode, nlen, ndist, have, next): no ib_sfields cell is there *)
  Lemma sf_wfree : forall (s : inflate_state) (M : word -> option byte) (a : Z) (bs : list byte),
    ib_sfields v s M -> S + 144 <= a -> a + Z.of_nat (length bs) <= S + 168 -> ib_sfields v s (wbytes M (zw a) bs).
  Proof.
    intros s M a bs SF H1 H2.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_d_SW v C) as DSW.
    destruct SF as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
    unfold ib_sfields.
    split; [apply cell_write_other; [exact Smode | ..]; tb_zl|].
    split; [apply cell_write_other; [exact Slast | ..]; tb_zl|].
    split; [apply cell_write_other; [exact Sws | ..]; tb_zl|].
    split; [apply cell_write_other; [exact Swh | ..]; tb_zl|].
    split; [apply cell_write_other; [exact Swp | ..]; tb_zl|].
    split; [apply cells_write_other; [exact Swin | ..]; tb_zl|].
    split.
    { intros Hm. destruct (Stabs Hm) as (T1 & T2 & T3 & T4 & T5).
      split; [apply cell_write_other; [exact T1 | ..]; tb_zl|].
      split; [apply cell_write_other; [exact T2 | ..]; tb_zl|].
      split; [apply cell_write_other; [exact T3 | ..]; tb_zl|].
      split; [apply cell_write_other; [exact T4 | ..]; tb_zl|].
      intros o Ho. apply cells_write_other; [exact (T5 o Ho) | ..]; tb_zl. }
    apply (ibarrs_wbytes v); [lia | lia | lia | lia | lia | lia | exact Sarrs].
  Qed.

  (* lens[i] = x *)
  Lemma sf_lens : forall (s : inflate_state) (M : word -> option byte) (i x : Z),
    ib_sfields v s M -> 0 <= i < 320 -> 0 <= x < 65536 ->
    ib_sfields v (iset_lens s (arr_set (is_lens s) i x)) (wbytes M (zw (S + 168 + 2 * i)) (Z_to_le_bytes 2 x)).
  Proof.
    intros s M i x SF Hi Hx.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_d_SW v C) as DSW.
    destruct SF as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
    unfold ib_sfields. cbn [is_mode is_last is_wsize is_whave is_window is_lencode is_distcode is_lenbits is_distbits
                           is_codes iset_lens].
    split; [apply cell_write_other; [exact Smode | ..]; tb_len|].
    split; [apply cell_write_other; [exact Slast | ..]; tb_len|].
    split; [apply cell_write_other; [exact Sws | ..]; tb_len|].
    split; [apply cell_write_other; [exact Swh | ..]; tb_len|].
    split; [apply cell_write_other; [exact Swp | ..]; tb_len|].
    split; [apply cells_write_other; [exact Swin | ..]; tb_len|].
    split.
    { intros Hm. destruct (Stabs Hm) as (T1 & T2 & T3 & T4 & T5).
      split; [apply cell_write_other; [exact T1 | ..]; tb_len|].
      split; [apply cell_write_other; [exact T2 | ..]; tb_len|].
      split; [apply cell_write_other; [exact T3 | ..]; tb_len|].
      split; [apply cell_write_other; [exact T4 | ..]; tb_len|].
      intros o Ho. apply cells_write_other; [exact (T5 o Ho) | ..]; tb_len. }
    apply ibarrs_lens; [lia | lia | exact Hi | exact Hx | exact Sarrs].
  Qed.

  (** IBMEM across one store into the state block, for a new walk state whose state block facts are restated *)
  Lemma ibmem_sw1 : forall (b : ibst) (w' : iw) (I0 : Z) (M : word -> option byte) (a : Z) (bs : list byte),
    IBMEM v b I0 M -> S <= a -> a + Z.of_nat (length bs) <= S + 7176 ->
    ib_sfields v (w_s w') (wbytes M (zw a) bs) ->
    ir_put (w_r w') = ir_put (w_r (b_w b)) -> ir_next (w_r w') = ir_next (w_r (b_w b)) ->
    ir_have (w_r w') = ir_have (w_r (b_w b)) -> ic_input (w_c w') = ic_input (w_c (b_w b)) ->
    IBMEM v (bset_w b w') I0 (wbytes M (zw a) bs).
  Proof.
    intros b w' I0 M a bs HM H1 H2 SF Ep En Eh Ei.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_d_ZS v C) as DZS.
    apply (ibmem_sstore v b w' I0 M _ C HM); [intros x Hx; apply wbytes_grows, Hx | | exact SF | | exact Ep | exact En
                                             | exact Eh | exact Ei].
    - intros x X1 X2. apply wbytes_inside; [lia | lia | intros Hx; apply X1; lia].
    - destruct (bm_zs _ _ _ _ HM) as ((ma & Cm) & _). exists ma.
      apply cell_write_other; [exact Cm | ..]; tb_zl.
  Qed.

  (* a store into [S + 144, S + 168): the same walk state *)
  Lemma ibmem_sfree_a : forall (b : ibst) (I0 : Z) (M : word -> option byte) (a : Z) (bs : list byte),
    IBMEM v b I0 M -> S + 144 <= a -> a + Z.of_nat (length bs) <= S + 168 -> IBMEM v b I0 (wbytes M (zw a) bs).
  Proof.
    intros b I0 M a bs HM H1 H2.
    pose proof (ibmem_sw1 b (b_w b) I0 M a bs HM ltac:(lia) ltac:(lia)
                  (sf_wfree _ _ a bs (ibmem_sf v b I0 M HM) H1 H2) eq_refl eq_refl eq_refl eq_refl) as H.
    rewrite bset_w_self in H. exact H.
  Qed.

  (** TABLE's four counters in the state: ncode, nlen, ndist, have *)
  Definition tcells (s : inflate_state) (M : word -> option byte) : Prop :=
    cell s6a_segs M (S + 144) 4 (is_ncode s) /\ cell s6a_segs M (S + 148) 4 (is_nlen s)
    /\ cell s6a_segs M (S + 152) 4 (is_ndist s) /\ cell s6a_segs M (S + 156) 4 (is_have s).

  (** one trip's stores: have + 1, then lens[order[have]] = hold & 7 (IbA_Tab4a's memory) *)
  Lemma ol_mem : forall (bx : ibst) (I0 : Z) (M : word -> option byte) (w : iw),
    IBMEM v (bset_w bx w) I0 M -> tcells (w_s w) M -> 0 <= is_have (w_s w) < 19 -> 0 <= ir_hold (w_r w) ->
    let M' := wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + 1)))
                     (zw (S + 168 + arr_get order_a (is_have (w_s w)) * 2 ^ 1))
                     (Z_to_le_bytes 2 (ir_hold (w_r w) mod 2 ^ 3)) in
    IBMEM v (bset_w bx (ll1_w w)) I0 M' /\ tcells (w_s (ll1_w w)) M' /\ ib_mframe v M M'.
  Proof.
    intros bx I0 M w HM (T128 & T132 & T136 & T140) Hh Hho M'.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (ib_order_range (is_have (w_s w)) Hh) as Ho.
    pose proof (Z.mod_pos_bound (ir_hold (w_r w)) (2 ^ 3) ltac:(lia)) as Hx.
    pose proof (ibmem_sfree_a (bset_w bx w) I0 M (S + 156) (Z_to_le_bytes 4 (is_have (w_s w) + 1)) HM ltac:(lia)
                  ltac:(tb_len)) as HM1.
    pose proof (ibmem_sf v _ _ _ HM1) as SF1. cbn [b_w bset_w] in SF1.
    pose proof (sf_lens (w_s w) _ (arr_get order_a (is_have (w_s w))) (ir_hold (w_r w) mod 2 ^ 3) SF1 ltac:(lia)
                  ltac:(lia)) as SF2.
    assert (EM' : M' = wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + 1)))
                              (zw (S + 168 + 2 * arr_get order_a (is_have (w_s w))))
                              (Z_to_le_bytes 2 (ir_hold (w_r w) mod 2 ^ 3))).
    { subst M'. f_equal. f_equal. lia. }
    assert (Es : w_s (ll1_w w) = iset_have (iset_lens (w_s w) (arr_set (is_lens (w_s w)) (arr_get order_a (is_have (w_s w)))
                                                         (ir_hold (w_r w) mod 2 ^ 3)))
                                           (wrap32 (is_have (w_s w) + 1))).
    { unfold ll1_w. cbn [w_s]. rewrite bits3_mod by lia. reflexivity. }
    assert (SF3 : ib_sfields v (w_s (ll1_w w))
                    (wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + 1)))
                            (zw (S + 168 + 2 * arr_get order_a (is_have (w_s w))))
                            (Z_to_le_bytes 2 (ir_hold (w_r w) mod 2 ^ 3))))
      by (rewrite Es; exact SF2).
    pose proof (ibmem_sw1 (bset_w bx w) (ll1_w w) I0 (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + 1)))
                  (S + 168 + 2 * arr_get order_a (is_have (w_s w))) (Z_to_le_bytes 2 (ir_hold (w_r w) mod 2 ^ 3))
                  HM1 ltac:(lia) ltac:(tb_len) SF3 eq_refl eq_refl eq_refl eq_refl) as HM2.
    rewrite bset_w_twice in HM2.
    rewrite EM'. split; [exact HM2|]. split.
    - unfold tcells. rewrite Es. cbn [is_ncode is_nlen is_ndist is_have iset_have iset_lens].
      rewrite wrap32_id by lia.
      split; [apply cell_write_other; [apply cell_write_other; [exact T128| ..]| ..]; tb_len|].
      split; [apply cell_write_other; [apply cell_write_other; [exact T132| ..]| ..]; tb_len|].
      split; [apply cell_write_other; [apply cell_write_other; [exact T136| ..]| ..]; tb_len|].
      apply cell_write_other; [apply cell_write_same; tb_zl | ..]; tb_len.
    - tb_mf.
  Qed.

  (** the next input byte lies in next_in's buffer or the one in() last served, with shz shadow *)
  Lemma tab_in_rng : forall (b : ibst) (I0 : Z) (M : word -> option byte),
    IBMEM v b I0 M -> ir_have (w_r (b_w b)) <> 0 ->
    exists P L, rng RNG P L /\ rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1)
      /\ 0 <= P /\ 0 < L /\ P + L <= 2 ^ 47 /\ P <= I0 + ir_next (w_r (b_w b)) < P + L
      /\ I0 + ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) <= P + L
      /\ L < 2 ^ 31 /\ LayoutA.amem_rng P L /\ (P + L <= bc_NF v + 32 \/ bc_NF v + 40 <= P)
      /\ shz s6a_segs M P L.
  Proof.
    intros b I0 M HM H1.
    pose proof (bx_NF v C) as (CN1 & CN2 & CN3). pose proof (bx_INP v C) as (CI1 & CI2 & CI3).
    pose proof (bx_NIN v C) as (NI1 & NI2 & NI3 & NI4).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & _).
    unfold IB_NFR in *.
    pose proof (bm_inrng _ _ _ _ HM) as (Hv0 & Hrng).
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & ZI & ZN & _).
    destruct Hrng as [Hr | [Hr | Hr]]; [lia | exists (bc_NIN v), (bc_NN v) | exists (bc_INP v), (bc_INN v)].
    - assert (L0 : 0 < bc_NN v) by lia.
      pose proof (ptw_iv (bc_NIN v) (bc_NN v) (bc_NF v) 64 L0 ltac:(lia)
                    (fun y Hy => proj2 (proj2 (bx_d_sN v C y Hy)))) as D.
      assert (T : bc_NIN v + bc_NN v <= 2 ^ 47) by (clear - Am_n L0 NI1; unfold amem_rng, SHB, HIGHMEM_LO in Am_n; lia).
      split; [exact (fp_nin v RNG FP L0)|]. split; [exact (fp_shNIN v RNG FP L0)|].
      repeat split; try lia; [exact Am_n | exact (ZN L0)].
    - assert (L0 : 0 < bc_INN v) by lia.
      pose proof (ptw_iv (bc_INP v) (bc_INN v) (bc_NF v) 64 L0 ltac:(lia)
                    (fun y Hy => proj2 (proj2 (bx_d_sI v C y Hy)))) as D.
      assert (T : bc_INP v + bc_INN v <= 2 ^ 47) by (clear - Am_I L0 CI1; unfold amem_rng, SHB, HIGHMEM_LO in Am_I; lia).
      split; [exact (fp_inp v RNG FP L0)|]. split; [exact (fp_shINP v RNG FP L0)|].
      repeat split; try lia; [exact Am_I | exact (ZI L0)].
  Qed.
  (** the arm's frame temporaries kept to the end: the shadow addresses of nlen and ndist (+0x554 stores them, the CODES
      return and CODELENS read them), and the entry's s9 = (S + 108) >> 3 at frame 176 (+0x430; the end reloads it) *)
  (* zlib 1.4 (                       , IbA_Tab1a / Tab2a): nlen's shadow address is at frame 32 (`sd a6,32(s1)` at
     + 0x5ac; 1.3.1: frame 384), ndist's at frame 88 (+ 0x548), and the arm spills s4 = (S + 108) >> 3 to frame 240
     (+ 0x410; 1.3.1: frame 344) *)
  Definition tfr (M : word -> option byte) : Prop :=
    cell s6a_segs M (FA + 32) 8 ((S + 148) / 2 ^ 3 + 2147450880)
    /\ cell s6a_segs M (FA + 88) 8 ((S + 152) / 2 ^ 3 + 2147450880) /\ cell s6a_segs M (FA + 240) 8 (Z.shiftr (S + 108) 3).

  Lemma tfr_w : forall (M : word -> option byte) (a : Z) (bs : list byte),
    tfr M -> 0 <= a -> a + Z.of_nat (length bs) <= 2 ^ 64 ->
    (a + Z.of_nat (length bs) <= FA + 32 \/ FA + 40 <= a) /\ (a + Z.of_nat (length bs) <= FA + 88 \/ FA + 96 <= a)
    /\ (a + Z.of_nat (length bs) <= FA + 240 \/ FA + 248 <= a) -> tfr (wbytes M (zw a) bs).
  Proof.
    intros M a bs (T80 & T72 & T176) H1 H2 (H3 & H4 & H5).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    split; [|split]; apply cell_write_other; first [eassumption | tb_zl].
  Qed.

  (** the loop head's relation (+0x618): s3 / s6 = the shadow addresses of ncode / have, s9 = order[]'s base, s11 =
      &have, s4 = &ncode (IBFIX); left in frame 400 *)
  (* zlib 1.4 (                       ): the locals over IbA_Tab8a's IBVARS3 with put in its frame slot FA + 296
     (IbA_Tab1a's spill; TABLE's walks write a2), and s4 = (S + 108) >> 3 kept from the arm (1.3.1: s4 = &have) *)
  Definition olr (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    IBMEM v bx I0 M /\ IBFIX v R /\ IBVARS3 (b_w bx) R /\ tcells (w_s (b_w bx)) M
    /\ cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w bx))) /\ tfr M /\ 0 <= ir_left (w_r (b_w bx)) < 2 ^ 63
    /\ cell s6a_segs M (FA + 296) 8 (bc_W v + ir_put (w_r (b_w bx)))
    /\ getr R 24 = zw ((S + 144) / 2 ^ 3 + 2147450880) /\ getr R 19 = zw ((S + 156) / 2 ^ 3 + 2147450880)
    /\ getr R 26 = zw IB_ORDER /\ getr R 20 = zw (Z.shiftr (S + 108) 3)
    /\ 0 <= is_have (w_s (b_w bx)) < is_ncode (w_s (b_w bx)) /\ is_ncode (w_s (b_w bx)) <= 19
    /\ 0 <= ir_bits (w_r (b_w bx)) < 64 /\ 0 <= ir_hold (w_r (b_w bx)) < 2 ^ ir_bits (w_r (b_w bx))
    /\ (forall j, 0 <= j < ir_have (w_r (b_w bx)) ->
          0 <= arr_get (ic_input (w_c (b_w bx))) (ir_next (w_r (b_w bx)) + j) < 256).

  (* the loop's exit (+0xa88): a1 = have = ncode, s9 = order[]'s base *)
  Definition olx (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    IBMEM v bx I0 M /\ IBFIX v R /\ IBVARS3 (b_w bx) R /\ tcells (w_s (b_w bx)) M
    /\ cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w bx))) /\ tfr M /\ 0 <= ir_left (w_r (b_w bx)) < 2 ^ 63
    /\ cell s6a_segs M (FA + 296) 8 (bc_W v + ir_put (w_r (b_w bx)))
    /\ is_have (w_s (b_w bx)) = is_ncode (w_s (b_w bx)) /\ 1 <= is_ncode (w_s (b_w bx)) <= 19
    /\ getr R 11 = zw (is_have (w_s (b_w bx))) /\ getr R 26 = zw IB_ORDER
    /\ getr R 19 = zw ((S + 156) / 2 ^ 3 + 2147450880) /\ getr R 20 = zw (Z.shiftr (S + 108) 3)
    /\ 0 <= ir_bits (w_r (b_w bx)) < 64 /\ 0 <= ir_hold (w_r (b_w bx)) < 2 ^ ir_bits (w_r (b_w bx))
    /\ (forall j, 0 <= j < ir_have (w_r (b_w bx)) ->
          0 <= arr_get (ic_input (w_c (b_w bx))) (ir_next (w_r (b_w bx)) + j) < 256).

  (* in() is called from the loop (ra = +0x634): nothing unread, fewer than 3 bits *)
  Definition oll (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    IBMEM v bx I0 M /\ IBFIX v R /\ tcells (w_s (b_w bx)) M
    /\ cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w bx))) /\ tfr M /\ 0 <= ir_left (w_r (b_w bx)) < 2 ^ 63
    /\ cell s6a_segs M (FA + 296) 8 (bc_W v + ir_put (w_r (b_w bx)))
    /\ 0 <= is_have (w_s (b_w bx)) < is_ncode (w_s (b_w bx)) /\ is_ncode (w_s (b_w bx)) <= 19
    /\ ir_have (w_r (b_w bx)) = 0 /\ 0 <= ir_bits (w_r (b_w bx)) <= 2
    /\ 0 <= ir_hold (w_r (b_w bx)) < 2 ^ ir_bits (w_r (b_w bx))
    /\ getr R 27 = zw (ir_hold (w_r (b_w bx))) /\ getr R 18 = zw (ir_bits (w_r (b_w bx)))
    /\ getr R 10 = zw (bc_CP v) /\ getr R 11 = zw (bc_NF v + 32) /\ getr R 1 = zw tab_OR
    /\ getr R 24 = zw ((S + 144) / 2 ^ 3 + 2147450880) /\ getr R 19 = zw ((S + 156) / 2 ^ 3 + 2147450880)
    /\ getr R 26 = zw IB_ORDER /\ getr R 20 = zw (Z.shiftr (S + 108) 3).

  (** the body (+0x670, bits >= 3): have + 1, lens[order[have]] = BITS(3), 3 bits dropped; back to the head or out *)
  Lemma ol_body : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    olr bx I0 R M -> 3 <= ir_bits (w_r (b_w bx)) ->
    exists R1 M1 pc, mstepsF s6a_segs RNG (mkst R (zw tab_OB) M s6a_rom) (mkst R1 (zw pc) M1 s6a_rom)
      /\ pc = (if is_have (w_s (b_w bx)) + 1 <? is_ncode (w_s (b_w bx)) then tab_O else tab_X)
      /\ ib_mframe v M M1
      /\ (is_have (w_s (b_w bx)) + 1 < is_ncode (w_s (b_w bx)) -> olr (bset_w bx (ll1_w (b_w bx))) I0 R1 M1)
      /\ (is_have (w_s (b_w bx)) + 1 = is_ncode (w_s (b_w bx)) -> olx (bset_w bx (ll1_w (b_w bx))) I0 R1 M1).
  Proof.
    fp_ctx v C RNG FP.
    intros bx I0 R M (HM & HF & HV & HT & CL & TF & Hlf & CP296 & G19 & G22 & G25 & G27 & Hh & Hnc & Hb & Hho & Hin) B3.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & Am_lf & Am_df & Am_or
                               & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). pose proof (bx_o_S v C) as OS. unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (DS : S + 7176 <= FA \/ FA + 472 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F20). pose proof HV as (V26 & V18 & V21).
    pose proof HT as (T128 & T132 & T136 & T140).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _ & _ & _ & _ & _ & _ & _ & ZO & _).
    pose proof (bm_rod _ _ _ _ HM) as RC.
    assert (C440 : cell s6a_segs M (FA + 440) 8 (S + 168)) by tb_fs.
    assert (C384 : cell s6a_segs M (FA + 80) 8 (S + 1384)) by tb_fs.
    assert (WS : forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None)
      by (intros y Hy; apply (bm_map_S _ _ _ _ HM); lia).
    assert (WL : forall x : word, S + 168 <= bv_unsigned x < S + 206 -> M x <> None)
      by (intros y Hy; apply (bm_map_S _ _ _ _ HM); lia).
    assert (P64 : 2 ^ ir_bits (w_r (b_w bx)) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia).
    assert (HMw : IBMEM v (bset_w bx (b_w bx)) I0 M) by (rewrite bset_w_self; exact HM).
    destruct (ol_mem bx I0 M (b_w bx) HMw HT ltac:(lia) ltac:(lia)) as (HM1 & HT1 & MF1).
    (* the trip's model state *)
    assert (Lh : is_have (w_s (ll1_w (b_w bx))) = is_have (w_s (b_w bx)) + 1)
      by (unfold ll1_w; cbn [w_s is_have iset_have]; apply wrap32_id; lia).
    assert (Lnc : is_ncode (w_s (ll1_w (b_w bx))) = is_ncode (w_s (b_w bx))) by reflexivity.
    assert (Lhold : ir_hold (w_r (ll1_w (b_w bx))) = ir_hold (w_r (b_w bx)) / 2 ^ 3)
      by (unfold ll1_w; cbn [w_r ir_hold irset_bits irset_hold]; apply Z.shiftr_div_pow2; lia).
    assert (Lbits : ir_bits (w_r (ll1_w (b_w bx))) = ir_bits (w_r (b_w bx)) - 3)
      by (unfold ll1_w; cbn [w_r ir_bits irset_bits irset_hold]; apply wrap32_id; lia).
    assert (Lhv : ir_have (w_r (ll1_w (b_w bx))) = ir_have (w_r (b_w bx))) by reflexivity.
    assert (Lnx : ir_next (w_r (ll1_w (b_w bx))) = ir_next (w_r (b_w bx))) by reflexivity.
    assert (Lin : ic_input (w_c (ll1_w (b_w bx))) = ic_input (w_c (b_w bx))) by reflexivity.
    assert (Ll : ir_left (w_r (ll1_w (b_w bx))) = ir_left (w_r (b_w bx))) by reflexivity.
    assert (Hho1 : 0 <= ir_hold (w_r (b_w bx)) / 2 ^ 3 < 2 ^ (ir_bits (w_r (b_w bx)) - 3)).
    { split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
      rewrite <- Z.pow_add_r by lia. replace (3 + (ir_bits (w_r (b_w bx)) - 3)) with (ir_bits (w_r (b_w bx))) by lia.
      lia. }
    assert (Hin1 : forall j, 0 <= j < ir_have (w_r (ll1_w (b_w bx))) ->
              0 <= arr_get (ic_input (w_c (ll1_w (b_w bx)))) (ir_next (w_r (ll1_w (b_w bx))) + j) < 256).
    { intros j Hj. rewrite Lin, Lnx. apply Hin. rewrite <- Lhv. exact Hj. }
    assert (CL1 : cell s6a_segs (wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s (b_w bx)) + 1)))
                                        (zw (S + 168 + arr_get order_a (is_have (w_s (b_w bx))) * 2 ^ 1))
                                        (Z_to_le_bytes 2 (ir_hold (w_r (b_w bx)) mod 2 ^ 3)))
                       (FA + 392) 8 (ir_left (w_r (ll1_w (b_w bx))))).
    { rewrite Ll. pose proof (ib_order_range (is_have (w_s (b_w bx))) ltac:(lia)) as Ho.
      apply cell_write_other; [apply cell_write_other; [exact CL | ..] | ..]; tb_len. }
    assert (CP1 : cell s6a_segs (wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s (b_w bx)) + 1)))
                                        (zw (S + 168 + arr_get order_a (is_have (w_s (b_w bx))) * 2 ^ 1))
                                        (Z_to_le_bytes 2 (ir_hold (w_r (b_w bx)) mod 2 ^ 3)))
                       (FA + 296) 8 (bc_W v + ir_put (w_r (ll1_w (b_w bx))))).
    { change (ir_put (w_r (ll1_w (b_w bx)))) with (ir_put (w_r (b_w bx))).
      pose proof (ib_order_range (is_have (w_s (b_w bx))) ltac:(lia)) as Ho.
      apply cell_write_other; [apply cell_write_other; [exact CP296 | ..] | ..]; tb_len. }
    assert (TF1 : tfr (wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s (b_w bx)) + 1)))
                              (zw (S + 168 + arr_get order_a (is_have (w_s (b_w bx))) * 2 ^ 1))
                              (Z_to_le_bytes 2 (ir_hold (w_r (b_w bx)) mod 2 ^ 3)))).
    { pose proof (ib_order_range (is_have (w_s (b_w bx))) ltac:(lia)) as Ho.
      apply tfr_w; [apply tfr_w; [exact TF | tb_len ..] | tb_len ..]. }
    destruct (Z_lt_le_dec (is_have (w_s (b_w bx)) + 1) (is_ncode (w_s (b_w bx)))) as [Lt|Ge].
    - destruct (tab_ob_loop M R FA S (ir_hold (w_r (b_w bx))) (ir_bits (w_r (b_w bx))) (is_have (w_s (b_w bx)))
                  (is_ncode (w_s (b_w bx))) F9 V18 G19 ltac:(tb_fs) G22 F24 G25 V26 ltac:(tb_fs) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) DS Am_S Am_or ZS ZO RC T140 T128 C440 WS WL RNG FpF FpS FpSs FpO FpOs Lt)
        as (R1 & MS1 & R1_26 & R1_18 & R1_11 & FR1).
      exists R1. eexists. exists tab_O. split; [exact MS1|].
      split; [rewrite (proj2 (Z.ltb_lt _ _) Lt); reflexivity|]. split; [exact MF1|].
      split; [|intros E; lia].
      intros _. unfold olr. cbn [b_w bset_w].
      split; [exact HM1|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
      split; [unfold IBVARS3; rewrite Lhold, Lbits, Lhv; split; [exact R1_26|];
              split; [exact R1_18 | rewrite FR1 by reflexivity; exact V21]|].
      split; [exact HT1|]. split; [exact CL1|]. split; [exact TF1|]. split; [rewrite Ll; exact Hlf|].
      split; [exact CP1|].
      split; [rewrite FR1 by reflexivity; exact G19|]. split; [rewrite FR1 by reflexivity; exact G22|].
      split; [rewrite FR1 by reflexivity; exact G25|]. split; [rewrite FR1 by reflexivity; exact G27|].
      rewrite Lh, Lnc, Lhold, Lbits. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Hho1 | exact Hin1].
    - assert (Eq : is_have (w_s (b_w bx)) + 1 = is_ncode (w_s (b_w bx))) by lia.
      destruct (tab_ob_exit M R FA S (ir_hold (w_r (b_w bx))) (ir_bits (w_r (b_w bx))) (is_have (w_s (b_w bx)))
                  (is_ncode (w_s (b_w bx))) F9 V18 G19 ltac:(tb_fs) G22 F24 G25 V26 ltac:(tb_fs) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) DS Am_S Am_or ZS ZO RC T140 T128 C440 WS WL RNG FpF FpS FpSs FpO FpOs Ge)
        as (R1 & MS1 & R1_26 & R1_18 & R1_11 & FR1).
      exists R1. eexists. exists tab_X. split; [exact MS1|].
      split; [rewrite (proj2 (Z.ltb_ge _ _) Ge); reflexivity|]. split; [exact MF1|].
      split; [intros E; lia|].
      intros _. unfold olx. cbn [b_w bset_w].
      split; [exact HM1|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
      split; [unfold IBVARS3; rewrite Lhold, Lbits, Lhv; split; [exact R1_26|];
              split; [exact R1_18 | rewrite FR1 by reflexivity; exact V21]|].
      split; [exact HT1|]. split; [exact CL1|]. split; [exact TF1|]. split; [rewrite Ll; exact Hlf|].
      split; [exact CP1|].
      rewrite Lh, Lnc. split; [lia|]. split; [lia|].
      split; [exact R1_11|]. split; [rewrite FR1 by reflexivity; exact G25|].
      split; [rewrite FR1 by reflexivity; exact G22|]. split; [rewrite FR1 by reflexivity; exact G27|].
      rewrite Lhold, Lbits. split; [lia|]. split; [exact Hho1 | exact Hin1].
  Qed.

  (** bits >= 3: the trip, no byte taken *)
  Lemma ol_step_a : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    olr bx I0 R M -> 3 <= ir_bits (w_r (b_w bx)) ->
    exists R1 M1 pc, mstepsF s6a_segs RNG (mkst R (zw tab_O) M s6a_rom) (mkst R1 (zw pc) M1 s6a_rom)
      /\ pc = (if is_have (w_s (b_w bx)) + 1 <? is_ncode (w_s (b_w bx)) then tab_O else tab_X)
      /\ ib_mframe v M M1
      /\ (is_have (w_s (b_w bx)) + 1 < is_ncode (w_s (b_w bx)) -> olr (bset_w bx (ll1_w (b_w bx))) I0 R1 M1)
      /\ (is_have (w_s (b_w bx)) + 1 = is_ncode (w_s (b_w bx)) -> olx (bset_w bx (ll1_w (b_w bx))) I0 R1 M1).
  Proof.
    fp_ctx v C RNG FP.
    intros bx I0 R M HO B3.
    pose proof HO as (HM & HF & HV & HT & CL & TF & Hlf & CP296 & G19 & G22 & G25 & G27 & Hh & Hnc & Hb & Hho & Hin).
    pose proof HV as (V26 & V18 & V21).
    destruct (tab_o_skip RNG M R (ir_bits (w_r (b_w bx))) V18 ltac:(lia)) as (R0 & MS0 & FR0).
    assert (HO0 : olr bx I0 R0 M).
    { unfold olr. split; [exact HM|]. split; [unfold IBFIX; rewrite !FR0 by reflexivity; exact HF|].
      split; [unfold IBVARS3; rewrite !FR0 by reflexivity; exact HV|].
      split; [exact HT|]. split; [exact CL|]. split; [exact TF|]. split; [exact Hlf|].
      rewrite !FR0 by reflexivity. repeat (split; [assumption|]). exact Hin. }
    destruct (ol_body bx I0 R0 M HO0 B3) as (R1 & M1 & pc & MS1 & Epc & MF1 & Pr & Px).
    exists R1, M1, pc. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS0 MS1)|]. split; [exact Epc|].
    split; [exact MF1|]. split; [exact Pr | exact Px].
  Qed.

  (** bits < 3 with input: one byte off next (+0x640), then the trip *)
  Lemma ol_step_b : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    olr bx I0 R M -> ir_bits (w_r (b_w bx)) < 3 -> ir_have (w_r (b_w bx)) <> 0 ->
    exists R1 M1 pc, mstepsF s6a_segs RNG (mkst R (zw tab_O) M s6a_rom) (mkst R1 (zw pc) M1 s6a_rom)
      /\ pc = (if is_have (w_s (b_w bx)) + 1 <? is_ncode (w_s (b_w bx)) then tab_O else tab_X)
      /\ ib_mframe v M M1
      /\ (is_have (w_s (b_w bx)) + 1 < is_ncode (w_s (b_w bx)) ->
          olr (bset_w bx (ll1_w (pull1 (b_w bx)))) I0 R1 M1)
      /\ (is_have (w_s (b_w bx)) + 1 = is_ncode (w_s (b_w bx)) ->
          olx (bset_w bx (ll1_w (pull1 (b_w bx)))) I0 R1 M1).
  Proof.
    ltac2:(KReplay.run1z (kr_t_IbA_Tab9a ()) [] "#5c|p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp'2p'3p'4g0000p,1vp,3RNGp,2FPp,1CO4g001HS10!s?%g002Jg003]S11p,1vO1O1S12g0050S13g005NS14Q!s%$g0063S15Q15!s7$5Q15g006XS16!s_%7O1S18O1!s$-3g007=!tZ2O3Q!tQ-8NS19!tL%Q13Q!t='!t5'!s%/!t&$S1:O1S1;!t0%S1<!t;'S1=!t>$9`!ur8!tB/;3S1>g00;PS1?Q!tM'g00;mS1@!tU'!uM&A!s6$5!s6+BO2S1CO2S1D!u#1!s%G5!s%I!vi$EO1S1FO1S1G!vs0!s$JS1HO2!tp$<!wP&<J!wP@=\S1I!wP-;O1S1J!s`$>o!vrAQ1>Q1?Q!se,!v>$KQ!tQ+8!tQ&@C!tQ@AUS1L!x{74!wH/MO1S1NO1S1OO1S1PO1S1Q!t,$Bh!tvIL!tv0R!tv,M!tv&D<!tv=Q!yR$ERS1S!ty:!yS,TO1S1UO1S1VO1S1WO1S1XO2S1Y!s[$!s@$Z!t@$Fe!u1IY!u'&[!u',6!u'&H9!u'?3!zQ@!s//!s2%!u1$\O1S1]O1S1^!z$?_!t,'5Q!sY%`O1S1aO1S1b!ti$IQ!vn@!uP$_!uP&c!uP,5!vj/d!u]&Jkg00L=S1eg00L[g00MGS1fQ1dO1S1gg00MeS1hQ1f!sd$!w:$iO1S1jO1S1kO2S1lQ1kg00NHQ!sN&U!t1%mO1S1npB1000S1og00NjS1pf3f2f1f0O4g00PHS1qg00PdS1rg00R<S1sg00SPS1tg00T_S1ug00UkS1vf4O3O1O1Q1BO2g00W:S1wg00WSS1xQ!u8$WmS1yQ1sQ1tQ1uQ1vf5!sZ%g00YES1zO3O1f2Q1pf6f5f4f3!tU$YcS1{g00Z>S1|p,1vf7f6f4O4Q!s=$[SS1}!s=$5O2!s9%\fS1~!t4,7O3S20!sE,^=S21g00_^S22Q20O1S23f4!sE'a2S24g00b4S25f4!w{$2!#7X3OO1S26!y/+27O2S28g00cHS29Q!s%7g00cgS2:!sW%;O1S2<O1S2=O1S2>O1S2?O1S2@O1S2Ag00dFS2BQ1s!tq&CO1S2DO5!tt%e^S2Ef4O1Q1{!s8%g<S2FQ1zQ2DO2Q1qQ2DQ1@Q!#7}%GO1S2GO2S2HO2!ua$Q24Q!uW>]!uP'I!s,%JO2S2KQ2A!~t%gXS2L!#9E'hjS2MQ2CO1O2!tp$Q1x!z8%jAS2Nf5g00kBS2OQ1g!t8$O!s]$keS2PO3S2Q!yJ$lAS2R!|3'>Q!#;t5!}R$S2SO1S2TO2S2U!|Y%2V!|Y$O1S2WO3!tN+Q2Nf5Q!tD,`O1S2XQ!tB%YO2Q!t=B5!sY$!v#'ZO2S2[!t?&\!t?+]!t?>!sj%MO1S2!u1$!tI&_!tI$g00mES2`O1!shA4!~O%2aO1S2b!sk+c!sk'n[!u5<2^O1S2d!u:&2!}S$O1S2e!t@&{Q!yI$g00o;S2fQ23O1S2g!yV&gg010SS2h!s>&i!yP+FQ2iQ2X!s4%!sl'Q1r!xq$S2j!sg&j!t[$iO1S2k!sb'!tB,11lS2l!sY&m!sY&m!zr&2jO2!sY%e!sY+f0O2S2nQ1qf0Q!#3Q18!#3Q$!tp-!t1$3DS2oQ1eg014VS2pg015oS2q!s_,9O3S2r!wc$1>g017CS2s!}+$!s;$f1O2O3S2t!tn&t!v~-!uO$uO1S2vO1S2wO2O2!#6Q$i201jpB1120!u=%!s$;g018[S2xQ1lQ1lQ2xQ1oQ1o!s/$e!ur%g0195S2yQ25!#>}&1:=S2zp,2fxf9!xs$1;>S2{O1f8g01<SS2|O5Q!sI'2Q2Rf0O1f1Q2|O5S2}O4!z/'ef0g01=fS2~!vE%>FS30Q1>Q2fQ22!vF,;O3S31O1S32O1S33!#=#'2S34Q2hQ!s>%5O2Q2{g01>cS36n010!s#$20000!z3$g01@8S37p,1vf8f!{b'qQ34Q!sd$1pg01AOS38!tH&<g01BaS39g01D6S3:!tc,<O3S3!#GH$4S3<f;f3f2O4!wK%!uV%!s~&3g01EIS3=Q!sM3!wQ'i212pcpB0121O2i222M1!s4$!sB$32R!s4%3O2f0Q!#:$%9f8f6!vk&!#9{$8!{L&!#9v,:O3S3>!s@'21Q22Q3>O1S3?f7!#71-7Q28Q2AQ!#8D$!sI%@O1S3A!#6R$2Ef7!#8?&!}%&3A!zV%3AQ!#8#27Q!#7U&Q!#7P&Q2MQ3@!#7K1Q2Nf8Q2QO2Q!#6;38Q!#5}$]!s>5!#4r$Q!#4m58Q!#4J$!#3k1Q2fQ3?O1S3B!u&&B!yM$!s9$C!u2+FQ3C!#3a7!v%%!#:z%3DQ!#3Y4Q2l!sL&E!sL&E!#3T%3DO!#3T/!#3J/!{<%F!#3C1Q2oQ1eQ2pQ2qQ!yz%!vi$!~z$3;O1S3G!~}+3H!t?&HQ!~e/!~`GQ!yR,9!yR+31!s3'21Q32!yR+!xG$8!y=,3FO1S3I!y5+8!y53I!tf&I!y548!y5:F!y569!y5:9!y5:9!y5?9!y5:33!tz&3!~f$!x},5!x}9!uq$J!sZ&J!x};!sL$K!sL&K!x}'JO!x}:3G!xu?!~1+=O3S3L!y&2L!#8~,3M!tA&M!y#RQ!#8Z?Q!#8U,!#8,'=!w/${O1f<Q!#8F$!#8-0Q2~Q1eQ!#7|7?O3S3NO1S3OO1S3P!#7|-Q!}U$!s>$RO2Q2{Q!#7w7Q!#7r%<!#7r-QQ!sZ$1pQ!#7m'@Q39Q!#7c-@O3S3S!#7c&Tf?!#7c6!so$3Q3=Q!sH3!vP'!#7X&!#7R&!#7L-!|f%;!|f+!tJ+>O3S3Uf<!|s+22Q3UO1S3V!sU'!|5%;!#7:0!sI$WO1S3X!}'+;!}'3X!xj&X!}'4;!}':W!}'6<!}':<!}':<!}'?<!#7:=VO1S3Y!u&&Y!xc$!s9$ZO!};-Z!};9!v%$[!sb&[!};;!sL$\!sL&\!};'[O!};:1sQ!zR%]!#7:?S!}62SO1S3^!}9,_!t?&_!}9S!yB%3Nf=!y5+3O!yB+!x7$<!#7&,]O1S3`!x}+<!x}3`!tV&`!x}4<!x}:]!x}6=!x}:=!x}:=!x}?=!#7&:P!tz&P!}v$!xm,R!xm9!uq$a!sZ&a!xm;!sL$b!sL&b!xm'aO!xm:3^!#7&GAO3S3c!xr2c!#7&-d!tA&d!xoP!#7$UA!#7$'@!#7$SCO3S3eO1S3fO1S3g!#7$-h!}C$!s>$i!#7$E@!#7$-hQ!sZ$!#7$-D!#7$2DO3S3j!#7$&kfC!#7$6!so$!#7$$!sH2!vP'!#7$>~Q3cf?O!#6e,!tL+BO3S3lO1S3m!sH+!{}$?!#6r0!sI$nO1S3o!|s+?!|s3o!xZ&o!|s4?!|s:n!|s6@!|s:@!|s:@!|s?@!#6r=mO1S3p!u&&p!xU$!s9$qO!}'-q!}'9!v%$r!sb&r!}';!sL$s!sL&s!}''rO!}':1sQ!zD%t!#6r?j!|~2jO1S3u!}%,v!t?&v!}%Q!y3%3ff@!x$/@!#6c,tO1S3w!xn+@!xn3w!tG&w!xn4@!xn:t!xn6A!xn:A!xn:A!xn?A!#6c:!#YV%3g!}Y$!x^,!#YI8!uq%x!sZ&x!x^;!sL$y!sL&y!x^'xO!x^:3u!#6cGEO3S3z!xc2z!#6c-{!tA&{!x`N!#6aUE!#6a'D!#6aSGO3S3|O1S3}O1S3~!#6a,40!}2$}O1S41!#6aED!#6a,40Q!sZ$!#6a-H!#6a2HO3S42!#6a%43fG!#6a5!so%3Q3=Q!sH3!vP'!#6a=!#F;%zO1fB!{^/C!#6D/!t_+FO3S44O1S45O1S46!|a+C!|a246!xH%46!|a4C!|a945!|a6D!|a:D!|a:D!|a?D!#6Q<22Q!uM%7O1S48!u2&8Q2hQ!s9%9!u:+FQ49!|y8!v1%:!sb&:!|y:!sL%;!sL&;!|y&4:O!|y:1sQ!z<$4<!}%?!y;%!|t,42O1S4=!|w+4>!t?&>!|wO!wy+D!x|,4<O1S4?!xg+D!xg3?!t8&?!xg4D!xg:<!xg6E!xg:E!xg:E!xg?E!#6J:~!tz%3~!}B$!xO,1!xO9!uq$@!uV&@!xO;!sL$!#_@%4A!xO'@O!xO:4=!#6JGIO3S4B!xT2BO1S4C!xT,!#]v%4D!xTL!#6KUI!#6K'H!#6KSKO3S4EO1S4FO1S4G!#6K-H!||$!s>$I!#6KEH!#6K-HQ!sZ$!#6K-L!#6K2LO3S4J!#6K&KfK!#6K6!so$!#6K$!sH2!vP'!#6K>!{M$F!|;-CO1!|8+G!|82!#6Y1JO3S4LO1S4MO1S4N!x9&N!|U4G!|U:M!|U6H!|U:H!|U:H!|U?H!#6>@!u2$OO1S4!#On%4P!x@$!s9$Q!{I-4Q!|m9!un$R!sb&R!|m;!sL$S!sL&S!|m'RO!|m:1sQ!z/%T!#6>?J!|h2JO1S4U!|h,V!t?&V!|hM!xd%H!xd54TO1S4W!sx&W!xO4H!xO:T!xO6I!xO:I!xO:I!xO?I!xO:4G!tz&G!|u$!x7,I!x79!uV$!#]^%4X!x7;!sL$!#\$%4Y!x7'XO!x7:4U!#5~GMO3S4Z!x<2Z!#EJ,4!#\_%4[!x9J!#5yUM!#5y'L!#5ySOO3S4\O1S4]O1S4^!#5y-_!|_$!s>$`!#5yEL!#5y-_Q!sZ$!#5y-P!#5y2PO3S4a!#5y&bfO!#5y6!so$!#5y$!sH2!vP'!#5y>EfJ!#5^@NO3S4cO1S4dO1S4e!wt&e!|54K!|5:d!|56L!|5:L!|5:L!|5?L!#5^@!u2$fO1S4!#Ni%4g!w}$!s9$h!{%-4h!|M9!un$i!sb&i!|M;!sL$!$%b%4j!|M'iO!|M:1sQ!yl%k!#5^?a!|H2aO1S4l!|K,!$&H%4m!|KK!xX24kO1S4n!sl&n!xC4L!xC:k!xC6M!xC:M!xC:M!xC?M!#5R:^!tz&^!|N$!x',`!x'9!uV$!#\>%4o!x';!sL$!#Z`%4p!x''o!x';4l!#5RGQO3S4q!x02qO1S4r!x0,!#Zt%4s!x0H!#5SUQ!#5S'P!#5SSSO3S4tO1S4uO1S4v!#5S-w!|T$!s>$x!#5SEP!#5S-wQ!sZ$!#5S-T!#5S2TO3S4y!#5S&zfS!#5S6!so$!#5S$!sH2!vP'!#cV>!{o/rO1S4!#XN%4{!{o4O!{o9!#6$-RO3S4|O1S4}!|+6P!|+,S4~!sA3!|/'S50!sA3!|20S51!sF3!|5'S5!{>2!#5U$|O1S53O1S54!uS%54Q2hQ!s9%!#}1-5!#}184}O1S5!#V=%56!|P;!sL$7!sL&7!|P&56O!|P:1sQ!yn$58!#5U?y!|K2yO1S59!|K+5!#U4%5:!|KI!x<+P!x<9!t\&!x#1Q!#5,9Q!#5,9Q!#5,>Q!#5,:!#eB%4v!|$$!v/+4x!w[858O1S5!#W\%5;!w[:!sL%<!sL&<!w[';!w[;59!#5,GUO3S5=!w`15=O1S5>!w`,!#Vu%5?!w`F!#5'UU!#5''T!#5'SWO3S5@O1S5AO1S5B!#5',5C!|&$!s>$D!#5'ET!#5',5CQ!sZ$!#5'-X!#5'2XO3S5E!#5'%5FfW!#5'5!so%3Q3=Q!sH3!vP'!#RSCR!{G:>!{G6T!{G:T!{G:T!{G?T!#Bk?!u~+VO3S5GO1S5HO1S5!$4H%5I!wE$!s9$J!zH-5J!{l81sQ!sj%KO1S5L!sj&L!{t;!sL$!$1A%5M!{t'L!{t;1sQ!y<%N!{|?!x;%!{o-EO1S5O!{o,!#T'%5P!{oG!vh/U!w]:U!w]:U!w]?U!w]:5!$<m%5B!z{$!w8,D!#3~8NO1S5Q!sZ&Q!w0;!sL$!#V8%5R!w0'Q!w0;5O!#3~GYO3S5!$+V1!s6%!w2'T!tA&T!w2D!#3yUY!#3y'X!#3yS[O3S5UO1S5VO1S5W!#3y-X!{Z$!s>$Y!#3yEX!#3y-XQ!sZ$!#3y-\!#3y2\O3S5Z!#3y&[f[!#3y6!so$!#3y$!sH2O!#3yD!y|+W!zq:X!zq:X!zq?X!#3PHZO3S5\O1S5]O1S5!#J=%5^!vt$!s9$_!{>/_!#3P;!sj$`O1S5!$/&%5!$/&:!sL%!$/&%5!$/&&5!$/&;1sQ!xk%c!#3P?!#Xt15ZO1S5d!{D,!#T%%5e!{DE!vf/Y!wC:Y!wC?Y!#36:!#^e%5W!z8$!vv,Y!#368cO1S5f!sZ&f!vn;!sL$!#TL%5g!vn'f!vn;5d!#36G]O3S5h!vs2h!#36-!#U'%5i!vpB!#34U]!#34'\!#34S_O3S5jO1S5kO1S5l!#34-m!{>$!s>$n!#34E\!#34-mQ!sZ$!#34-`!#342`O3S5o!#34&pf_!#346!so$!#34$!sH2O!#34M[!zW:\!zW?\!~tI^O3S5qO1S5rO1S5!#Sk%5s!v\$!s9$t!z|/t!~t<!sj$uO1S5!#Hp%5v!{+;!sL$!$-9%5w!{+'vO!~t>!xS$x!~t@o!{#2oO1S5y!{&,z!t?&z!{&C!vd/]!w%?]!~Z;l!t9&l!y^$!v\,n!~Z9xO1S5!#SX%5{!vT;!sL$|!sL&|!vT'{!vT;5y!~ZHaO3S5}!vY2}!~Z/!#yb%5~!vV@!~XVa!~X+`!~XTcO3S60O1S61O1S6!$u?+2S63Q2hQ!s>%4!~XF`!~X-63Q!sZ$!~X/d!~X3dO3S65!~X&66fc!~X6!so%!~X$!sH3O!~XN_!z=?`!~@IbO3S67O1S68O1S69!x=%69!vD$!s9$:!y>-6:!~@;!sj%;O1S6!#S0%6<!zj:!sL%=!sL&=!zj&6<O!~@=!x;%>!zr?!w:%!ze,65O1S6?!zh+6!$$p%6@!zhA!vb/a!vb:62!sr&2!y#$!v=,4!v=86>O1S6!$%r%6A!v5;!sL$!#Jg%6B!v5'A!v5;6?!}yHeO3S6C!v:2C!}y-6!$&=%6!$&=>!}wVe!}w+d!}wTgO3S6EO1S6FO1S6!$&/-6H!zY$!s>$!$&/Fd!}w/HQ6!$&/2h!}w3hO3S6!$&/&6Kfg!}w7!so$!}w%!sH2O!}wNc!}ZIfO3S6LO1S6MO1S6!$%z%6N!v#$!s9$O!zC/O!}Z<!sj$PO1S6!#Q2%6!#Q2:!sL%!#Q2%6!#Q2&6!#Q2;1sQ!wv%S!}Z@!$#v16JO1S6T!zI,U!t?&U!zI?!}@0!#}Z%6G!xH$!u{,!#}Z86SO1S6!$%+%6V!us;!sL$!#Hq%6W!us'V!us;6T!}@HiO3S6X!ux2X!}@/!#~u%6Y!uu<!}>Vi!}>+h!}>TkO3S6ZO1S6[O1!};/\!z:$[O1S6]!};Fh!};/\Q!sZ$!};/l!};3lO3S6^!};'_fk!};7!so$!};%!sH2O!};F!|{16XO1S6`O1S6!#Qn%6a!uZ$`!xJ02h!v>0jO3S6b!xA$!}&;bO1S6cO1S6!$Y1%6d!z5;!sL$!#QU%6e!z5'dO!}&>!wb$f!}&@^!z02^O1S6g!z3,h!t?&h!z3=!|b&]!|b9fO1S6!#Oj%6!#}o:!sL%!#}o%6!#}o&6!#}o;6g!|bHmO3S6k!uX2k!|b/!#H<%6l!uU:!|`Vm!|`+l!|`ToO3S6mO1S6n!|`1o!z+$nO1S6p!|`Fl!|`/oQ!sZ$!|`/p!|`3pO3S6q!|`'rfo!|`7!so$!|`%!sH2O!|`E!|,+!wW&!{x:!t`+nO3O1S6sO1S6!%+9%6t!yU;!sL$u!sL&u!yU't!|&?!w+$v!|&@!$#<16qO1S6w!yS,!$Ux%6x!yS;!{r3vO1S6!$V0%6y!uC;!sL$!#Q$%6z!uC'y!{r<w!{rHqO3S6{!uH2{O1S6|!uH,}!tD&}!uH8!{sVq!{s+p!{sTsO3S6~O1S70!{s071Q2hQ70O1S72!{sFp!{s-71Q!sZ$!{s/t!{s3tO3S7!%4K$4S74fs!{s6!so%!{s$!sH3O!#9UM1rQ6|O1S75!w@%75!y+:!|%/r!|%$76O1S7!#~L%7!#~L&1rQ7!vE$!{`=!vq$!#~Q?!us%!y>,7!t>$!#~Q+7!#~Q%7!#~Q8!u2378O1S7!#|7%7;!tx-8!tx=7!#{nHuO3S7<!t}2<O1S7!$Tw+7!$Tw%7!$Tw6!{;Vu!{;+t!{;TwO3S7?O1S7@!{;1A!{;$@O1S7B!{;Ft!{;/AQ!sZ$!{;/x!{;3xO3S7C!{;'Dfw!{;7!so$!{;%!sH2!{;O2lQ7=O1S7!%23%7E!xa-=!z[@7?!tp$!zX=!#Qb17!#Qb-7F!t>&F!xV6g01Fgp,1vp,1C!t,,>!s%$!%XzL!%QF,!%Jk+!s$?S7Gg01H:S7HO2Q1XO2Q!%]i'2S7I!x2&!s:'Q2HO2S7J!ye+g01IOS7K!sH,13Q1VO1S7LO2S7MQ1zO3S7N!uE$!sJ+!w6%3!%SA&5!%Eh$7OO1S7PO1S7QO1S7RO2S7SO2S7TO2S7UO2S7V!v;%7IQ7V!|'Vz!|'+y!|'T|!#5/$W!|$1X!|$$WO1S7!#wbFy!|$/XQ7!#wb2}!|$3}O!#8:'Zf|!{}7!sl$!{}%!sH2!{}F!vg%1{Q7JQ7U!vpV~!vp+}!vpSp+01A!vs%!#Na07\!vs$[O1S7!#NaF}!vs/\Q7!#Na1p+01B!vv2!s:$!vy,^!tZ$!v|7!su$!v|%!sK5!w#G!vv$1{Q7NQ7T!w#Up+01C!w&'!u@%!w,VE!w,%_!w,1`!w,$_O1S7a!w,E!tK$!w0/`Q!s]$!w02F!w06F!w0,b!t]$!w07!su$!w0%!sK5!w0GNQ7Tg01Io!#6G01qQ1z!%R-'O2S7c!s='!%RE-=O2S7d!#58%e!tc'K!sH,!#5$$f!#5$%gO2S7h!#4<%cQ7h!xIYH!xI/G!xIWJ!xI%i!xI1j!xI$iO1S7k!xIIG!xI/jQ!s]$!xI2K!xI6K!xI,l!t]$!xI7!su$!xI%!sK5!xIG!w#$1{Q7eQ7g!w0YL!w0/K!w0WN!w0%m!w01n!w0$mO1S7o!w0IK!w0/nQ!s]$!w02O!w06O!w0,p!t]$!w07!su$!w0%!sK5!w0GeQ7gg01KA!#?t37GQ!%l#&O2S7qQ!#@3+!s=&g01LTS7rO2S7sQ!#=Q$t!|X-!%le'XO2S7u!|X&vO2S7w!|X&qQ7w!xNYQ!xN/P!xNWS!xN%x!xN1y!xN$xO1S7z!xNI!$Q^-7yQ!s]$!xN2T!xN6T!xN,{!t]$!xN7!su$!xN%!sK5!xNG!w#$1{Q7tQ7v!w0YU!w0/T!w0WW!w0%|!w01}!w0$|O1S7~!w0I!$Gc-7}Q!s]$!w02X!w06X!w0+80!t]$!w07!su$!w0$!sK6!w0GtQ7vg01Mh!|X0g01O;S81g01PLS82g01PiS83!|P+R=S84O2S85Q!s-%6Q1{Q81Q12Q8!#Hm+Q1!tO$S87!sE'!|l'!}6$88!s='!%yQ'JO2S89!s='!#;>/8:!s='!$I`&1Q!}G%81!$It'g01SRS8;!~a'!sE%g01TeS8<!sJ+V9S8=!sJ4WMS8>!sJ+XaS8?!sJ4Z4!#LZ/2v!#Kn'!sJ,[KQ13Q2u!s;,Q2`Q1b!sI-\cQ1ZO2!s3%^3!s3$!s$3S8@O2S8AO2S8BO2S8CO2S8D!sl&6Q8D!|%YZ!|%/Y!|%W\!|%$8E!|%08FQ2hQ8EO1S8G!|%IY!|%-8FQ!s]$!|%2]!|%6]!|%,H!t]$!|%6!su%!|%%!sK5!|%F!w#%1{Q87Q8C!w0Y^!w0/]!w0W`!w0%I!w01J!w0$IO1S8K!w0I]!w0/JQ!s]$!w02a!w06a!w0,L!t]$!w07!su$!w0%!sK5!w0G!w#$1{Q88Q8B!w0Yb!w0/a!w0Wd!w0%M!w01N!w0$MO1S8O!w0Ia!w0/NQ!s]$!w02e!w06e!w0,P!t]$!w07!su$!w0%!sK5!w0G!w#$1{Q89Q8A!w0Yf!w0/e!w0Wh!w0%Q!w01R!w0$QO1S8S!w0Ie!w0/RQ!s]$!w02i!w06i!w0,T!t]$!w07!su$!w0%!sK5!w0G!w#$1{Q8:Q8@!w0Yj!w0/i!w0Wl!w0%U!w01V!w0$UO1S8W!w0Ii!w0/VQ!s]$!w02m!w06m!w0,X!t]$!w07!su$!w0%!sK5!w0G:Q8@g01_C!#aL+!$~$,8!#?w07HO2S8!&6^$FO1S8ZO2Q12O2Q2FQ12Q8Y!#<h$[!#J0,!#bR$S8\!#J&$8]!#<p%[Q8]!xHYo!xH/n!xHV21!xH%^!xH1_!xH$^O1S8`!xHIn!xH/_Q8`!xH422!xH522!xH,a!t]$!xH7!su$!xH%!sK5!xHG[Q8]g01`]p!#Es'g01b2S8bQ2FQ7s!x$,!#EG'!#Oc'O!#j='F!#Dw'f0O2!#jJ$7d!xV%cg01bLS8dQ1w!sS'2f1!sM%1!#h6,O2O1S8e!sM-!t8&f!w@$f!sV%7s!sP'gQ!sz/85!sz,!#Gm&!sP%!y`$eQ8g!uR%!#j~'!&9H$O3O3Q8gg01d<S8hQ1AQ2GO2S8i!#[x&AO2S8j!#lV&!$6l%1zQ2HO!#l'%S8k!s/'l!sN&!s\%mg01ddS8ng01e@S8o!t,%f1O3pB0000i242Ha!wX$4S8pQ8mQ8n!t9'!t-+pB1!sF$qQ!to%1BO2S8rQ!td+1B!td+1C!td,s!s/'t!t#&!tO%!#`M$!tO%!tI'u!tI01CO2S8v!tL1wg01edS8x!&E>18y!s\'!s=&O2Q8v!s:'K!u;-!tZ$z!u;&7RO2S8{!u;,7R!u;+7S!u;,|!s/'}!u;07R!u;5~!u;0!sk,!u8&90Q8x!&@v'91!tq'_!u#0c!u#292g01fUS93!#a:194!sY'!#b2+95!tK'!sH$6!s4'f!s{37Q93!#62,!sT$8!sv'!{y+Q!sh,M!sh39!uC$!&Ee%9:!sb'YO2S9;!uF-[!s_3<!s_$L!x1/9=!sT'L!x16R!sh3>Q8xQ!&9j&9?!sN&2[O2S9@!s_,2\!s_3A!s_$!&;d%9B!sN'UO2S9C!s_-V!s_3D!vM$!#\#/9E!tn'!#4?'!s7'!sE$F!vX'u!ss3G!|U'!$1C/p+02DO3S9HO1O1S9IO2!|o-!sQ4EO3S9J!sQ%K!}4,@!t#9!#ip%S9!xW$!x:2!}S1!sb4G!sb'N!{X3!}j1!tI$9N!#8A$1!{]+!vX$!#<O%9O!sS'2O2Q!vA+8!wo4P!y:$9!y:0QQ95!y+-D!sZ3R!#='$g01gFS9Sg01gfS9TO1g01hRS9UQ!s3&i2S9V!sP%iPS9WQ1ef2O2f!sB$nS9XQ1eO1O4S9Yg01jLS9Z!s8$g01jjS9[g01kNS9\!s;'l9S9]g01lXS9^Q9^g01m8S9_g01mXS9`Q!sQ&Q9]Q!sG$Q!sB$n<S9a!sB;`S9b!sB:oDS9c!u5%ooS9d!um$6O2S9eg020RS9fQ!s<&!&MS%2S9gO4g0219S9hO7Q!t&9Q!s}$Q9gg021YS9ig022@S9j!s<$eg022cS9kQ1eQ2kO2S9lO3S9mO4Q9hO7O7S9nO6S9og023FS9pQ9^O1Q9oO8g023h!tA,_O2S9qg024Jf0f2g025<S9rQ2~g025VS9sO2Q1x!s6%66f0f!yE$sO3dg026b!uR$zf1O3O4S9ti254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!&:V$8i294__x!#?|$9!#C^,Ff0!#>d,>f0!uk&uO2O2g027AS9!#:@%!sV&1!tu$1qf2Q1>f1!sV&wO2O2S9xQ9v!zn/!|'$8!s+$9f0f!#?T,DO3i2:7__arith!u&$:i2;8__sat297!s8$;i2<!s8'8!s8$<i2=!s8'9!s8$=i2>!s8%300!s8$>i2?!s8'1!s8$?i2@!s8'2!s8$@i2A!s8'3!s8$Ai2B!s8'4!s8$Bi2C!s8'5!s8$Ci2D!s8'6!s8$Di2E!s8'!u&%Ei2F!s8'!u&%Fi2G!s8'!u&%Gi2H!s8&1!u&%Hi2I!s8'!u&%Ii2J!s8'!u&%Ji2K!s8'!u&%Ki2L!s8'!u&%Li2M!s8'!u&%Mi2N1H!s1$Ni2O2Hx!xs$Oi2P1!s1%PQ1eQ8c!#Cl%!#D1&!#n%,!xR&!$>v$1!xH-Pg027^!#cf-!sZ/Q8iQ8lQ8pQ8qQ8rQ8tQ8uQ8wQ8{Q8}Q8~Q90Q94Q97Q98Q99Q9?Q9AQ9BQ9DQ9EQ!#99=>!#I-%2S9z!#96>?!sN'!#90A@O3S9{!sQ%!#6p2|!#90AAO3S9}!#93$~!#Ae3:0!#966~!#962S:1Q9OQ9Pf2Q9rg0291g029W!sZ$AO2O2Q8jeS:2O1S:3!ss&9~!uOD!$&U&!t=+S:4f:Q!sn%5Q8|f=!s3&6Q8sf@!s3&7Q8kQ9SQ9TO1Q!#9J%Q!#9%%Q!#8w%!#6^Ak!#4n$O2S:8Q9i!s7'=O2S:9!#6L%Q9qQ9!#4_$!zk%!|c%7!uK'=O2f!|-%:i2Q7!{>$4!|,%Qi2R!s7%3!|b%Ri2S!s7&!}?%Si2T!s7&!sj%Ti2U!s7%2!}O%Ui2V!s7&!sj%V!sN'W!s_&!t:%Wi2X!s7&!}@%Xi2Y!s7&!}?%Yi2Z!s7&!}>%Zi2[!s7&!uP%[i2\!s7&!u[%\!ts']!s=&!tb%]!uC'^!ue&!u2%^!s+$Q!|af9zQ9|Q:0Q!z0'Q:3Q:4Q!x|$Q!xu$Q!xnf!xc&l!xXI2k!xX,!u`%!u}%!vB%!s+$T!s+$U!s+$V!s8-W!s+$X!s+$Y!s+$Z!s+$[!s+$\!sh-]!sz-!vn&f0O7Q!#T4%d!#Fb19y!#K:,O2S::!wD=yQ8z!wJ11Q92!wP1:Q9<Q9=Q9>!#5?MC!#4o'!#5<'9I!~T29K!#4c2!#4`/9L!#FP?!#GN/124!y'&9QQ!#EB&!xw5Y!xr,[!#CF82:8S:;!y69!#3=?!#Be%Q:9O3S:<Q9fQ9g!y[+!saFgQ9lO3!s^$e!s^&S:=O7S:>Q!#C4&:>O8!zP;!#Ag$!#A_/!y7%1>f0!#4n%?f!y:'wf0!y3%@!sL,!#x6$f!#Zq&>f2!#</$:Af!#9U0!#AQ,!#N5,9!#AX+!t`$!{w%;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#>N$I!s+$J!s+$K!s+$L!s+$M!s+$Ni2_1P!s1$_Q::p+01e!&G|%!#`H$2!#`u&kQ2N!#_H$!&cB%A!&c,$:BO2Q2R!#[p+1S:C!#`5%!s]7Z!s]&D!s]%!&}F,:E!s]>3Q1\O!&dH%:F!sb&2O1S:G!s\@7P!s\+H!s\&YO1S:I!t:A5Q1NO1!sa+J!sa$g02:\S:K!${e2!sc0B!sY&LO2Q2Ng02;hS:M!xf&:LO2S:N!tJATO1S:O!sm&P!sm$Q!sh,PO2S:QO3!se<4Q7OO1S:R!u4+S!uo&I!w1,TO3O2!s$,!#g@W26!#g@,25!#g@V8O3O1S:!#lb0:VQ2hQ:UO1S:!#lbH25!#g@,:VQ:!#lb429!#g@59!#g@':X!t]$!#g@5!su%3Q3=Q!sK6O!#g@D!wn/4Q!|=$!|/75Q!{y$!{k75Q!{X$!{P75Q!{=$!{575Q!zu&Q!zp95!zL$Q!zL75!y}$Q!y}45Q!yb$!yT4!se26!uA=6!uA=6!uA=6!uAB6!uA=6!uA:6!uA7!{mY:!{m/9!{mW<!{m%Y!{m1Z!{m$YO1S:[!{mI9!{m/ZQ!s]$!{m2=!{m6=!{m,\!t]$!{m7!su$!{m%!sK5!{mR8!y7=9!y7=9!y7=9!y7B9!y7=9!y7:9!y78!sc2:!t|=:!t|=:!t|B:!t|=:!t|::!t|5!{3Y>!{3/=!{3K9{O1S:]!z~1^!z~$]O1S:_!z~I=!z~/^Q!s]$!z~2A!z~&!#T;$O4S:`p+02@!zq7!sh$!zq%!sK5!zqR<!xX==!xX==!xXB=!xX==!xX:=!xX6!sa2>!t_=>!t_B>!t_=>!t_:>!t_3!z7YB!z7/A!z7LHO1S:a!z71b!z7$aO1S:c!z7IA!z7/bQ!s]$!z72E!z7'!%74&:dp+02D!z77!sh$!z7%!sK5!z7R@!x;=A!x;BA!x;=A!x;:A!x;4!s_2B!tBBB!tB=B!tB:B!tB1!yUYF!yU/E!#<sVH!#<s$e!yb1f!yb$eO1S:g!ybIE!yb/fQ!s]$!yb2I!#<s5I!#<s+h!t]$!yo7!su$!yo%!sK5!yoRD!x8BE!x8=E!x8:E!x82!s]2F!sx=F!sx:F!sx/!y0YJ!y0/I!y0WL!y0%!$`_0:j!y0$iO1S:!$`_H2I!y0/jQ:!$`_42M!y06M!y0,l!t]$!y07!su$!y0%!sK5!y0RH!wn=I!wn:I!wn0!s[2J!s[:J!s[,!xIYN!xI/M!xIWPO3S:mO1S:!%5X0:o!xL$nO1S:p!xLIM!xL/oQ:p!xL5Q!xL6QO3S:!%5a&:r!tc$!xO7!sx$!xO%!sK5!xORL!wW:M!wW,p+02>Q1~Q:m!w0$!xD5O!#Vr+2dO1S:s!#Vm%t!#3\$!%,\$:qO1S:u!uV$3!si>1]O1S:v!si&w!si%1rQ!sa,!s^:5Q2a!#Wz$x!sc&y!sc&y!sc+!#3AZS!yv/R!yvWUO3S:zO1S:{!yv1|!yv${O1S:}!yvIR!yv/|Q!s]$!yv2V!yv6V!#3D+~!t`$!ys7!su$!ys%!sK5!ysRQQ!xp1!t[/S!t[&!xz6RQ!xd-!s]2TO3O1S;0!xy6RQ!x^-!sH'!zk5S!t+2!wZ$;1!sw6S!sw0!sH'!yUXW!yU/V!yUWY!uo%2!yR0;3Q2hQ;2O1S;4!yRIV!yR-;3Q;4!yR5Z!yR6ZO3S;!%au&;6!t`$!yU6!sx%!yU$!sK6!yURU!xv>W!yU/!sZ-V!wz/!sZ2X!sZ,p+02CQ21Q;2!s\$!y=%24Q25!wu&UQ2=Q!%Df$;5O1S;7!&[c'!sL,!'Mb12IO1S;8O2S;9Q2=g02=;S;:Q!sbG!$e1%!&O5$1S;;O2S;<!sl%>SS;=!sl'!ts/[!ts$f!sA&O!#GY[\!z]/[!z]W^!z]%>O1S;?!z`/@!z`$!s>$A!z`I[!z`/@Q!s]$!z`2_!z`6_!#54';B!t`$!z]7!su$!z]%!sK5!z]F!wC+Y!y80!tV/\!tV&!x^1ZQ!y%$Q;:!sV3]!vX%C!sY7<!sY$=Q!sD&!sA-!xi,C!xi+!sc/[!t>,;>!t%4[!t%->!t%1[!t%&;?O5!ye[`!ye/_!yeWb!v3%DO1S;E!ye/F!ye$!s>$!$k3H2_!ye/FQ;!$k342c!ye6c!ye,H!t`$!ye7!su$!ye%!sK5!yeO]!y5<`!ye8^!x/,!sV2a!vX%I!xD1^!yG-!sA$!yE2_!y#-D!sa1_!y#'EO5!x}Yd!x}/c!x}Wf!uK%J!#;C0K!xz$JO1S;L!xzIc!xz/KQ!s]$!xz2g!xz6g!xz,M!t]$!xz7!su$!xz%!sK5!xzOa!xJ<d!xz+!sS+b!xG,!sS2!$jx&5g02?l!t`$!s=$!u~$p+02\p!yu$5!x1,!x:/!'nG&f1f0O3S;N!s;/Q1>Q1?f!$KK%;O!'n[%>Q82Q1?!s+$>!s_$2S;!'JF,!sU$Q;OO!%{@,O3S;Q!yS$F!$F=$2S;R!wi&!'`U%;S!sF&;P!%-7$;T!sG$!$E6$Q1>!w~%!%Hf$!uy/!$k8$;U!yE%!%j}%;VQ;P!#6-'FQ1>Q;VQ1yQ!sN%!sC$!tN%f0!$0@%8ZO2S;WO2S;XQ1{Q81!uS'Y!s5$b!tk&1YO!$+2%Q!'u]12b!#=l$!so$[!$+F$S;\g02AQS;]!x;&e!$^<%2!s$5i2`1L!yD$`!yL&_!#7D%!x$4!wq%!vs%!vi%!v_%!vT7h!vT6i!vT%^!vT%_!vT&_!vT5_!vT$^!vT0!v?%!v6%;\Q!uQ+f!uQ=!uL1!#3iXi!#3i-h!#3iVkO3S;`O1S;!#gi0;bQ2hQ;aO1S;!#giI!%ml-;bQ;!#gi5l!#3l5lO3S;d!#3o&!}^$!%mu6!sx%!#3o$!sK5!vs0!#H19!yE]j!yE&!vG%f!v?%!&=0%;g!y85g!y8$f!y8Hh!y8E!#4O82f!wH&!#4L1!#3u$S;h!#4L72!}w%i!#4L3h!#4L0!uD'zf!}i$j!v?,2FQ;iQ7S!#35%!vG$2!vG&k!vG'dO1S;k!vG%!%la%;lQ;i!vG2l!vG$!sN$!sC$!vG,81!ty%Q!#3o+i!#3o';[f!v?$!vd,i!sT$!vd>!|nYm!|n/l!|nWoO3S;mO1S;!#_E0;o!|n$nO1S;!#_EI!%mz-;oQ;!#_E430!|n530!#=\+q!t`$!|k7!su$!|k%!sK5!vh0!|k<!zZ/4!zZ:4!zZ&r!zZ84!zZ%s!zZ4r!zZ;!+#x$!zW-s!zW24!zW&m!#8?5!%oW$;t!wV%!%o3%;uQ;s!zd2u!zd$!sN$!sC$!zd04!zd2s!zd/4!zd1k!sT$!zd8!v]0!$73+!v]15!v]&v!v]85!#?+$w!v]4v!v];5O2S;x!yi&!#?l$!vg'w!vg25!vg&n!~@'!{:$y!vZ%!%pJ%;zQ;w!vZ2z!vZ$!sN$!sC$!t;%f1Q;W!vU&1!u/%!va-w!va/5!va1l!sT$!va6!~?X31!~?-30!~?V33O3S;{O1S;!%D%0;}!~?$|O1S;!%D%H30!~?/}Q;!%D%434!~?64!~?+<0!t`$!~?7!su$!~?$!sK6!vb'!~??!zZ'7f3!zZ88!zZ%<1!zZ88f4O2S<2!zZ3<1!zZ;8O2S<3!zZ,4!ym+<2!zZ28!zZ%31!~C532!~C$<4!wZ$<!%rS%<5Q<2!zg1<5Q1yQ!sN%!sC$!zg&4!zg/8!tT'!zg%<2!zg/8!zg1o!sT$!zg7!vZ59!vZ&6!vZ89!}^$<7!vZ46!vZ;9O2S<8!vZ,!sf$9!v]'7!v]29!v]&2!~9'{O1S<:!vP%!%sK%<;Q<7!vP2;!vP$!sN$!sC$!vP&5!vP/9!+8b%!vP'7!vP/9!vP030!sT$!vP4!~7Y5!~7/4!~7W7O3S<<O1S<=!~70<>Q2hQ<=O1S<?!~7I4!~7-<>Q!s]$!~728!~768!~7,@!t`$!~76!su%!~7%!sK5O!~7M!zI&;!zI&A!zI8;!+&l$!zF2A!zF;!'l~%!zC%!~/$B!yV+f<!s8%C!zL2<!zL&5!~'66!~'%D!wN%!%uC%<EQ<C!zY2E!zY$!sN$!sC$!zY&8!zY$S<F!z\&<!'~t&!z\&C!z\/<!z\13!sT$!z\5!uc+=!uc/9!t]-f=!}G%G!u`2=!u`&6!u`&!z'%H!uS%!$]T%<IQ<G!uS2I!uS$!sN$!sC$!uS&9!}-/=!tP'!uP&G!uP/=!uP14!sT$!uP2!}+Y9!}+/8!}+W;O3S<JO1S<K!}+1L!}+$KO1S<M!}+I!+5P-<LQ!s]$!}+2<!}+6<!}+,N!t`$!}+7!su$!}+%!sK5O!}+E!yI%?!yI/<!yI/@f<O2S<O!yI2@!yI&9!|'6:!|'%P!vM%!&J0%<QQ<O!yV2Q!yV$!sN$!sC$!yV&<!yV/@!t]'!yV&O!yV/@!yV17!sT$!yV3!uN+=!uN/Af=O2S<R!uN2A!uN&:!{q'!xp$S!uA%!&tn%<TQ<R!uA2T!uA$!sN$!sC$!uA&=!uA/A!tP'!uA&R!uA/A!uA18!sT$!uA0!{oY=!{o/<!{oW?O3S<UO1S<V!{o1W!{o$VO1S<X!{oI!+,M-<WQ!s]$!{o2@!{o6@!{o,Y!t`$!{o7!su$!{o%!sK5O!{oE!y:%?!y:/Df@O2S<Z!y:2D!y:&=!{b6>!{b%[!v@%!+%}%<\Q<Z!yG2\!yG$!sN$!sC$!yG&@!yG/D!'pq&!yG&Z!yG/D!yG1;!sT$!yG1!u?+EfAO2S<]!u?2E!u?&!&/y&!xT%!#bV$<!#bV%<_Q<]!u22_!u2$!#bV$<]!u2+A!u2/!tA$!u2-]!u2/E!u21<!sT$4!{QcA!{Q/@!{QWCO3S<`O1S<!#bb0<b!{Q$aO1S<!#bbH3!'}v-<bQ<!#bb43D!{Q6D!{Q,d!t`$!{Q7!su$!{Q%!sK5!{QF!y'%GfCO!#L/2H!y$&A!{A6B!{A%e!v0%!&y'%<fQ1>fHfDO2S<g!y>2f!y>$!sW$Q<g!y>+D!y>/!sa$!y>-g!y>/H!y>1?!sT$4!{H1!u/%I!u/&B!{1'!x4$h!tz%!&PR%<iQ1>fIfEO2S<j!tz2i!tz$!sW$Q<j!tz+E!tz/!sa$!tz-j!tz/I!tz1@!sT$4!{8aE!{8/D!{8WGO3S<kO1S<l!{81m!{8$lO1S<n!{8I!'vM-<mQ<n!{85H!{86H!{8,o!t`$!{87!su$!{8%!sK5!{8F!xs%K!xs&D!z|6E!tU&2S<!'Oo%<pQ1>fKfGO!#6+0!sk&E!sk6F!{i%q!y<$1yQ!s0'>fLfHO2S<r!yO+H!yO/!sD$!yO-r!yO/L!yO1C!sT$4O2!te9F!{G'!xC$s!tX+!s0&>fMfIO2S<t!tX+I!tX/!sD$!tX-t!tX/M!tX1D!sT$4!{#_I!{#/H!{#WK!w9%u!z|1v!z|$uO1S<w!z|I!'n~-<vQ!s]$!z|2L!z|6L!z|,!uG$!'o+6!su%!z|%!sK5O!#76I!xN&H!z56I!uz%y!x[+!s0&>fOfK!y;'1qfL!xX/PfL!xX/1>!s8'!x^,P!x^1G!sH$4!z6,1qfM!sy/QfM!sy2!s8&!sy,Q!sy1H!sH$4!yW]M!yW/L!yWWO!v[%z!yW1{!yW$zO1S<|!yWI!'f\-<{Q!s]$!yW2P!yW6P!yW,}!t]$!yW7!su$!yW%!sK5!yWF1qfO!wo/TfP!wo2!s8&!wo,T!wo1K!sH$4!xh'81fUfQ!sj2!s8&!sj,U!sj1L!sH$4!xY[!&3&-3!&3&V3!&3&$<~!xY0=0!xY$~O1S=1!xYI!&3&-=0Q!s]$!xY2!&3&53!&3&+=2!t]$!xY6!su%!xY$!sK6!xYF81fWfS!w`2XfT!w`1X!w`1O!sH$4!s\2YfU!s\1Y!s\1P!sH$4!x<Y!&46-3!&46V3WO3S=3O1S=4!x?15Q2hQ=4O1S=6!x?I!&49-=5Q!s]$!x?2!&4953XO3S=7!xB'8!tc$!xB7!sx$!xB%!sK5!xBG!wX'[fW!wX1[!wX1Sf\fXO4g02B]!uR'Wp+03V!u\$p+03M!$?O%!%KD$yQ1sQ!vc%9O1S=:O2Q8b!u-':Q1zO3!s7$!sX$!&2c&!#:%%VQ2sQ=9!w;%;!tb%1>Q=;Q=:O2S=<Q1>!sZ,!&3:+S==O!#@H+!&4+&Q!si'!s^&!s='!&4>+S=>!vK'!sd+!u;,7O1S=?O1S=@!u;0@!u;AW!u;$?!t-%A!u;,AQ=@O2S=BQ!t|:!sR&=BQ!te,!{qY!&3~-3!&3~V3\O3S=CO1S=D!{q1E!{q$DO1S=F!{qI!&4%-=EQ!s]$!{q2!&4%53]O3S=G!{q'H!tc$!{q7!sx$!{q%!sK5O!#AAH!xa'!tN/Z!#I5&!xh,!sK5[O!{P$IO1S=J!y,AZ!y,$I!vd%K!y,,KQ=JO2S=L!y,;!sR&=L!y,/!%NdR!%It$8ZO2S=M!%I`+!%}k$qQ1zQ;WO!%To&=N!s/'O!%I^/8Zf!%V{2=P!%Ia/!sk,!%Vs%=Q!%KQL3iO3S=RO1S=SO1S=T!%l$?3jO3S=UO1S=VO1S=W!u@+!%WP93kO3S=X!xC%O!%l$M3!&+K$=YO1S=!uy4!%Ys5=Z!t/0!%La+!%YN'=Z!t|DmO3S=[O1S=\O1S=]O2S=^!s|'f8!%Y=$=_Q=NQ:6Q8|Q:7Q8sfC!s?&`Q8kp-0!s%%!#37&!s%9g02D3S=aQ9Tg02DSS=bg02E?S=!%j=$2EhS=dQ1eQ2AO2S=eQ!s?$Q!s:&@O2S=f!s:1?O2S=g!s4':O2S=hO3O3O3g02FQS=iO2!%O[&O3!%O]+VQ1e!s+7WQ1ef7O2S=jf3!%U}&O4f:!sA&5O2S=kO4f2!s^69O2f4!s[66O2S=lO4O4f1!tC<8O2f:!sc1!s2/!sV4:!sV=O4O4!%R5A!%Q6A!%nL$5!,;n$2S=mQ9ig02G=S=n!sG$!%^@$!wl$oQ1fQ1FO1O3S=p!%R>'!%md&[!%S@[j!tY-]O2!s1'`O2O3S=qQ9e!%R{%!sO/VO2S=rQ=mO3!tYKa!tpU=rQ9fQ=q!t1&g02G`S=s!sX7f<O6!tSxg02HDS=t!t^$t!uy-UO2S=u!wj'!$f=&2!+tQ$1S=vO2S=wO3S=x!sK&8Z!vr%yQ!%t9+8O2!v_'!uO:=!uOH!%e0D7GO2S=z!tJ-NO2S={!%XA&=|!t3`!%`M%!#3$$aO2S=}!t$+~!zfl=zQ=wO3!w<'XO2S>0O3S>1!y@$u!tA'>2!zNw:8!%\L/S>3!w{;>!w{1!uU@eQ9iQ!~1+S>4O8!s$1!%\gFi2a4__x3!s4$ai2b4__x4!s4$bi2c4__x5!s4$ci2d4__x6!s4$di2e4__x!sr%ei2f4__x!sz%fi2g4__x9!s4$gi2h5__x1!#;n$hi2i4__p!%x}$ii2j4__p!#Bg$ji2k4__p!t[%!#:UJQ1qf7!#W&$!#B%$1>f9f:O!&9K%>f7!$9N%!#f%$8Q1>f:f;O2O2!$#W,82Q82f5Q=vO2!}#$f8O2f>!s{%7Gf8O2Q<B!t0+Q7G!sQ%!ya%5!$/l&<3fCO2Q<F!#?=-!s+J!%`3'!s+$a!s+$b!s+$c!s+$d!s+$e!s+$f!s+$g!s+$h!s+$i!s+$!,=e$k!#yL%!#?3242O3S>6O1S>7O1S>8Q2k!vU&!&C;0=vO2S>9O2S>:!sp$>p+041Q2sQ!s`%;!vy%xf!'ct$>;!sF$ftfxQ12!%bA4!t$,>8Q1y!sk&<fTfXf\p+023p+02Qp+02Zp+02gp+030O!%b,$:i2l!%na%!%p~$li2m!s7&!{>%mi2n!s7&!%cP$n!s+$!%kG$!%kk$!%k}Yi2o!t#&!%qF$o!t,%i2p!s=&!%q;$!&%P$mi2q!s=&!|x%q!s+$l!v`$!#PZ$!'+9$;WO2g02Hg!#M2&]p+03\p+03Zp+03SO5g02J:!#T'%Z!#JY%\!#ex%=GO1S>=!#ea$!#NQ$Q29Q2:O1!v{$=O1Q1e!'3B7p+03^O3S>>O!',j/!s6%S>?f0O2O!}7%0O7f0Q1z!#Jw0!#K7-!%nK?8xfmQ1Cf]O3!&3,,?fnQ1C!#G>+!%nr/=MQ=OQ=PQ=Q!%n~R40O3S>@O1S>AO1S>B!#JS?4!&ID$>CO1S>D!#HR1>8!#J6P43O3S>E!v_%F!#J6E>F!#J698x!$>c%yfuO!'ez->G!$>f$!sl%>G!&<~/!$?@&{fwO!$?@2!u>2!%pz'!%pw3WQ1ef!t9$H!#Er_!#;1%!%ow'>I!#<?C`!#=qUeg02K=S>JQ:8!&5G&6S>K!t;,!#==[!sw+!#@FG!u_,LO7!#<cDS>M!}K$n!#Yv%1!#V'$!&4:&S>N!#\m,!$Uj%!$aw%>O!x;1!#9$$S>Pf0!#W8446O3S>QO1S>RO1S>SfK!|3&!t\$!%rH~!%rH9i2r!&2M&!v0%ri2s!s8'!#7~$si2t!s8'!&$2$ti2u!s8'!&%o$uO2!$tq'3[!#tl+]Q>?O2g02KdS>T!#5m'1zO2S>UO2!#5w+!#5o<_O3S>V!}~%W!#5r,!s9&X!#5r-Q1z!$ux%LAS>YQ1eQ>U!s}$!tk']!tk,_!#vY5`O3S>Z!t$%[O2S>\f0!tu-!tr/>!+'G'>[!uH$O3S>]O5i2v1z!t]$vf0Q1zg02L]!~_+1O6!t[,\!t[,^Q>XO2!yt%!t<1!uk%>X!t2&O5Q!uO%1>Q>\!zM&!uW-^f0!t}8!u\/aO3S>!,^N$>_!vq-!s9&`!wg&aO3O5!u@+>\g02M>S>bQ>\!u>1]Q>\!tC+>]!tq+>a!ti0_!ub&a!w?6bO3S>c!tN%d!w8;!sF&ef0!th1`Q>bQ>`!tc1^!t<&`Q>`!vs5_Q>`!sk$+02[!#<=_qQ1Cfa!#<=1r!#<=x!$^P%S>f!#<7@5!#<7$gO1S>h!#]c4!#4+$iO2S>j!#b6'>k!#<EG7O3S>l!tT%m!#<EFmO2S>n!#<H@}fy!#<H0o!#<H/o!#<H6p+01@f{!#<KH>MQ!#799:O3S>pO1S>qO1S>rfO!w/&pB!&&[~!&&[Ar!s+$s!s+$!#:U$uO!#oj,!{'&!~c%d!#4+'!+-v%>!+[c&!#30+!}#5cO3S>t!x6%u!#3M'!t02!#3A4!%-1%f0O3S>!+/J%>!,7X+!}H'u!}H$u!}H$!sz8!tI%Q>uO3S>!+/l%>w!u-'1k!s\'Yg02M_S>xQ1jf0O2S>!']L%>yQ;[O2O2S>zg02NI!#I+&fp+03e!uY$p+03\f1!#kVS!}Y0!}S:>F!}9/>f!|t2>hO2S>{!#F0=>i!|L@!}P,!|A0!#hs'>i!t@+!|l,Q!#hA3Q=`Q8!#YU$!&7/U!#C7W!&7&'!#Zj$|!#Y\1}!sdBgQ9i!sj,!#[a$;ZO2S>~!#b}'O7S?0!#E++n!&75O!yp&>f0Q1XO2!&Qv1;!',X%S?1Q9x!#C[-!s+$9f0Q!zK%GO!#SY+fF!#36/l!s+$m!s+$!#RSk!s+$o!sz-!#R=%!s+$!#R2'!uR%!#U@&!tx%1O2S?!|e$qQ?2!&kc%eO7i2w2Hy!v:$wi2x1!s1%xQ1kQ>zQ1wQ1xQ1n!|X$f1O1Q9pQ1mO1S?3O3!&O-/xg02O_!#{#'b!sY$!#Vn,>p+03d!#435eO3S?4O1S?5O1S?6O2Q2lQ?5O1Q1r!s-%!#3;-?4O1O1Q?6O3fkfgp+01Sp+01Op+01Bf}!~Gy8O2S?7!~J-F!~J3f!#9l2S?8!~J1h!#wB3?9!~M1{!~M1S?:!~P,>k!~7?!~43!#P:a9mQ9fQ!#nq$!#nf$7QO1O3S?;!}z'?<!#g%_!#i,%!#Nc'?=!#P/B>L!#eLF!to+!#OZF!yl$FQ9u!%?%$?>Q!#b1$!~l${Q>OQ1qf!$R-$!#OH6f!&BQ+p+02Vp!%Xb$!t0$!~c~!~cGp+02_!{qr?7Q?8Q?9Q!zUI!#gE%!zXV!xn:I!#ka:3O6O7S??!#nR`e!&V`,BO2S?@!zZ+A!zZDI!t'EfQ=o!zZN!s+$i!#k&&{Q2n!#7j$B!#:F%!tq$CQ1{Q;j!%9\%A!ze9!#hS$!#hG:;O3S?DO1S?EO1S?F!#hG$?Fp+039!#WV$!#dx$!{8~!{8Gf1f[fWfSfOfCp+023f?f>g02Q9!#C{&ep+03d!#9s'[O5f3f!$xO%p+03ifcf_Q1yQ?5O1f|!#OT\tQ1Cfd!#OT1u!#OTf>m!#O:@!&FO$?G!#LW$!$,t>4!&ES&!#d_A>qO1S?H!#O'E?HO2S?I!#O'?p+01Af|O!#O--?J!#O--?J!#O-:Cf~O!#dSZ!#3[D>4!~|C!#d>D!#cKD>LQ>4!~<%!#bNC?KQ1eQ;XQ;R!#bQ%2!#bQ0!$<@%1zf!,zx$f3Q;W!~A6!~G+S?L!#R=7=O3S?MO1S?NO1fPfR!#Tr$!~5/!#R<~!#R<L!'jM,!$A1<!%\$-3!%\$&!sE%f0!&SM$RNS?OO1g02SdS?P!sO%:Ig02TfS?Q!+u<%!#Ei$e!#Ei5fO3S?RO1S?SO1S?T!zV/O2O3!tC$!$BK+kQ2Nf0!%yk%:sQ2Pg02UcS?U!s7%O2dO3S?VO!%nB$>Q2lQ?SO1Q>T!#FY0R!#FY$TO3!~5,!tQ%!xf$O2!%up2!tD,vQ2PQ!t?&v!t?&X!t?+?W!'Rt$!se<x!se-x!se&Y!se%82Q1y!t~%!u{,!so$hQ1gO1S?ZQ!&yy&VFS?[f0Q=aQ?Z!%~?,aO1S?\!t2,?\!t2$!sN37OO1S?]!sN-]!sN81NO1S?^!sN-^!sN/?X!s/'Y!s/'VQ9SQ?ZO1S?_!$:E$!s$&2g02WMS?`O!%s:+f2!#<Y$a!%sF$3ff1!#h,$1000i2y1q!|~$!+4r%O2i2z2R'!~5$zO2!{&Ge!{&/d!{&5Q?OO1Q!zx%dQ:IQ!zs2f!zs6gO3S?bO1S?cO1S?d!zsI:tO2S?e!zW-c!zW6!+C}$?d!zW0!t5$f!zW<:wO2S?g!z@'f!z@;:yO2S?h!z%-c!z%4!yy'Q!yt4!yl$!y82!yX$!s:3^!s:/:w!s/'y!s/'tQ!y03Q?`O3S?i!t{&!x}+g!x}/!xx1!xr%!$O9Xh!y&/g!wt$S?j!$O<E=UO1S?k!$O+/?lQ2hQ?kO1S?mO!$O+Gg!$O+,?lQ!s]$!$O+1k!$O+%!$H2%4S?np+03j!$Nt5!sh%3Q3=Q!sK6O!$NtD!|N@g!vJ/f!|NAf!|N6hQ2sQ=SO1S?o!|6D!|+/=!#7]5=!#7]%o!|++=T!{|7!{r+=T!{r6!{h/=S!{h7!zH5i!zH=!v[3?j!v?+1!v?2g!v?6i!v?$VO1S?p!#3OF1!&1L'!vF&V!vF6U!vF%p!vF,!#:u:1!&'l+>Q=!#:[91!&']'!vT&V!vT@2Nf3f1O2!vZ&j!vZ;!}tYl!zP/k!$Z/VnO3S?qO1S?r!~%1s!~%$rO1S?t!~%Ik!~%/sQ!s]$!~%2o!$Z/5o!$h;'?u!t`$!~67!su$!~6%!sK5!~6F!v^:!'Z?-3i!~013!zo2i!zo6k!zo$YO1!zlG4!zl3\!zl6[!zl$2s!sD$O3Q=^!zi84!zi0]!zi94!zi3\!ziC6!zi-m!zi<!t2/5!uK21sQ!ye%v!#=g5q!uS'?v!t{%!#=l'vO1S?w!}N:5!uc/?w!uc95!uc2?v!ucC7!uc-n!uc9!}LX40!yl/o!}LK>6O1S?!'~U0?y!}<$xO1S?!'~UH3o!}</yQ?!'~U443!}<&>!,B~&?{p+042!}/7!sh$!}/%!sK5!}/F!w4,!y?2>A!y75>@!y7'>A!y7->B!y/:8!y//>D!y/98!y/2>C!y/C:!y/,41!y/:!t0/9!tU08!tU99!tU/><!tPA;!tP-2!tP7!zWY4!zW-43!zWLQO1S?!%dy0?}!zW$|O1S?!%dyH43!zW/}Q?!%dy447!zW'l!zW&@0p+046!zW7!sh$!zW$!sK6!zWO;!x+0!#JO9<!y[3g!y[C>!x1-5!x18!t-/=!y40S!t%A?!t%-6!t%5!y2Y8!y2/7!y2LpO1S@1!y20@2Q2hQ@1O1S@3!y2I7!y2-@2Q!s]$!y22;!y2&?DO1S@4!y5%5p+04:!y56!sk%!y5%!sK5!y5O?!#9N2G!xhCB!we-9!we5g02WmQ>p!#y%w!#eh4GO3S@6O1S@7O1!#ff@HO3S@8O1S@9O1S@!+]7%!#fl=IO3S@;O1S@<O1S@=O2S@>O!#fx?!sh2JO3S@?O1S@@O1S@A!#g8E@!#n/0!$,w5@A!u0DKO3S@BO1S@CO1S@D!sy,!#s_s!#s$D!#rHj!$g%+:O1S@E!$fQ'!#rXS?BQ!#rD0!ss$!#rDSPO3S@FO1S@GO1S@H!#rD$@Hp+03!|,$K!#rD~!#rDLp+034fF!#qR[p+01JQ1Cfy!#qU0p+01K!$B-xLO3S@IO1S@J!~5CMO3S@KO1S@LO!#qxDNO3S@MO!$zlS4OO3S@NO1S@OO1S@P!~%GP!~%:!#r8-Vp+01R!#Mw-S@Q!#r;-@Q!#r;:Xp+01!#jf/!#r><?KQ!#o/9RO3S@RO1S@SO1fefg!wF%!#o/~!#o/X!,ct'e!#NH%3:Q>pO1O1S@TO1S@U!#HJ&q!#HJ5p!#HJ'q!#:t$IO!#R%$!s{+1rQ!sn%VQ1>Q?H!#Aa$!sG/y!sG$Q82Q>r!#;k,!sI$!ws&!,3G%@U!xr'!,1k%O!#Pj/!u8'@4O1S@WO1S@X!u3&?E!#Ph5D!#Ph'E!#JW,?F!s~&!u;2!sv$Y!u;$F!u;8W!u;%1y!t<%!u@9X!u@&X!u@'Y!u>-!#BbW!%hq-4!%hqV4?O3S@ZO1S@!+c20@\Q2hQ@[O1S@]!#BrH!%hq-@\Q@!+c544!%hq54!%hq+@^!t`$!#B|6!su$!#B|$!sK5O!#B|H!{K-?!#4^$1!y8'N!y86M!y8+N!#Vz1!,im%!y=4!t&%!uR/>O3S@_!|_%`O1S@aQ1>!sQ&@_O1S@bO1!yg8`!yg+!sI%!yg72l!sN$S@c!yo&c!yo'a!|/7!tp+@!$[<$@dO1S@e!t`-!xv$f!t`:d!t`,f!t`?!s|$!&G?%@!,]I&@e!{Oa!%ho-4!%hoV4CO3S@hO1S@!'$P0@j!{O$iO1S@!'$PH4!%ho-@jQ@!'$P44!%ho54!%ho+@l!t`$!{O7!su$!{O%!sK5!{OL!zK8AO3S@m!{_,!xc&!s8$!x`7!sh5BO3S@n!yS%o!x}+1sQ!s;%!y&=oO1S@!%as%@p!|Y,@o!|Y+2!tJ6@h!t:%q!t:0h!t:AqO1S@!-fv%@r!t:-q!t:'!zAY!%gx-4!%gxK!#M`$s!z11t!z1$sO1S@u!z1I!%gh-@tQ!s]$!z12!%gh&!#NO$v!z#%wp+04!%g^6!sk%!z#%!sK5!z#M!y=7EO3S@x!z#&!w~,x!w~@!sm5!+,z&@yO1S@!$nJ%@!#E_,@!,^0%O2g02YG!vJ$,1C!uD$!sg$!vX$p+04=!#Hx_WQ!s{$1G!#H{4X!#H{xYO3S@{O1S@|O1S@}O2S@~!#I%>ZO3SA0O1SA1O1SA!$R`%!#I+=[O3SA!v~%A4O2SA5!#Fc0SA6!#I5A\O3SA7!sh%8!$OZ3A9!#I55A8O2SA:!#I80SA;!u~03:QA3O1SA<!t&%=O2SA>!us33:QA7O1SA?!sL%@!uh8!yh2]O3SAAO1SAB!s\%CO2SA!+2W'SAE!s/'F!us6!ss2^O3SAGO1SA!+6_$AI!u{5J!u{7IO2SAK!u{3L!#L85ep+01aO!#L8-AM!#L8-AM!#L8:gp+01cO!$?P}!$?-N>L!$Q\InQ>NQ>O!ts/!#V6$!#N#7aO3SANO1SAOO1f!{>'!s{$!#M}~!#M}Qi2{!$y9%2!'w^${i2|!s8'!'{}$|O7!/Fj%!#7y/GQ3:Q@6O1O4p+04F!#yO$4D!#yO44FQ2sQ!#`@%!#6a+2O3O4g02Z`SAPg02[>SAQQ@vQAQQ1{!tA7I!tA$;O1SARO4SASp+04H!tG&F!tG6H!tG$<O1SA!$?#3SAU!#;f%!/8p$!&mu&~f0!s2'21Q22f0O1QAU!s8&4Q25QAU!-qN-f0!|q%V!-bB&QAUO!-Sc0A!&oJ%AV!-E82!sr$!-E98!s~%!-7^&!-Dk$!-DV$!-D<$!-D#6!tZ'!%TV%AWQ2h!s=-X!tJ+FQAX!,MH9!sS'Y!sj&Y!,Do;!sP'!%Sn%AZ!#3L&!#PJ%!#@B&!,=#-f1!uL&2!ss-!#LI+f2O!#Li&sQ1s!s5%!#hE$SA!-[z%A!-[zJ!s$/i2}1i!~'$}g02\SSA\!yy7HQ@vO4SA]!{I%!yq%E!yq6G!yq$9O1SA^!yq/SA_O2SA`O3SAa!yw0OO2SAb!s7$~Q@!s6&cQ!y~'!#AR$AdQAaO2SA!vX%!y9%a!z,,!t@%fO5SAgQ!z+&aO1SAh!we0A!$on%Af!z/&SAi!sw1!-LE9@vO1SAj!z6%SAkQ!#Do%kQ2NfOQ2QO2SAl!-L>$Am!sD3YO2SAn!-LA$Ao!sD3!v7$pQ2!-LD'Aq!sI3cO2SAr!-LG$As!z01fQAdO1SA!,Tj%AtQ2h!s9&u!uY%v!sT&Au!{A$SAwQ!{D2AjO1SA!,Sm%A!/&g&SAy!t91l!sO&!#C^%A!#;e'!/&j%SA{!{B7QARO1SA|O1SA}!sN%~Q!{L7Q3:Q@?O1SB0!{U0QB0O1SB!{Y,B!#Ac%B2!{Y6SB3O2SB4O2SB5O2SB6O2SB7O2SB8O2SB9O2SB:O2SB;O2SB<O2SB=O2SB>O2SB?O2SB@O2SBAO2f0QA\QAbQBAQAP!wV%!#6S%BO!$xV&!wo$f0!'u23fP!'l[8fP!'e$8fP!'^/8fP!'WV=fP!'Qi8fP!'LX5fP!'LU+SBBO2SBCO2SBDO2SBEO2SBFO2SBG!~w%~1b!~w$~!uq3D!uq1!s?&G!'x0+SBH!v70EO3Q!s|%!sw9F!sw+!s_-!s},!vc'SBI!s}0GO3QB!#a4%!t#9H!t#2!sg-!t,,!wR'SBJ!t,0IO3QBE!#6#&!t/9J!t/8!so-!t5,!xI'SBK!t5/!xD,B!/Z$%!t<=L!t<>!s|-!tB,!yM0SBL!uV0NO3QBC!tB,!tD;P!tDD!t#-!tJ,!zT'SBM!tE0QO3QBB!tE/!tG;S!tGJ!t/-!tM,!{c1f0!'}R3!tD'p+04:!#6f$:SO2f>Q:SQ9rQ2~Q?`O2SBNO2O6!sG&P!sG%PQ!s<0L!s<%L!s<1J!s<%J!s<1H!s<%H!s<1F!s<%F!s<1D!s<%D!s<1B!s<%B!s<'AbeQA\QAcQB@!va$!%/y$lQ@9!#dQ4@8O1O1QA^O!#dL&@!/1T%SBO!#7c%!#35-tO2SBP!/jD%!#3i4wO2SBQQ2RQ1rQA|O1SBR!sN%!sK-yO2SBSQ2RQA}!zG%T!wE+v!u$,@:Q1ZO2SBU!tV0!tL$!uH'<!uH6!/b_$ATO3Q@!%tS$!t2$V!si-Q!u7,!tJ6!#dP%9!#[7/BW!tT&!so4!tz$=!tz&X!ud-!uZ$!t5%!t2/\!v',O!$:~'BO!vm4O!$3j'BU!u9%Y!sC0!$,x%BW!sC%ZO2fGQA\QBYQBZfCf?O4O4Q1yQAjO1f!y0$xf6O6QAzf:O6QAc!y>%eQB?QA\!#A',UQ2=QAu!'BS,QAa!'C%+AdO1SB[O5SB\!sH1!'=O&!sH%]O5SB^!s~-[!s~$tO5SB_O2SB`O2g02\nSBa!%@T$4E!tK+Q1YQA`p+01\!$/[~!$/[,UO3SBbO1SBc!x`%d!#ZL>VO3SBeO1SBfO1SB!#jK%!#ZL=WO3SB!#d;$BiO!#Tt1SBj!#ZIAXO3SBkO1SBlO1SB!%?r3SBn!#WO5BmO2SBo!#WO1Bp!#ZL2BhO1SB!'eS$2SBr!#ZI5Bk!sD$1SBsO!#ZF9@{O1SB!%<T$Bu!uZ5v!#Z08A0O1SBw!s]%x!uO5y!uO7xO2SBz!uO3{!$252Bx!t{2A=O2SB|!s_'SB}f5!%zE$B~!#J4&4!sZ+!#^#+SC0f;!sO%C1Q=NQ:7Q8|Q=`Q8sfF!s?&2!%-b[>L!%k7H!%X%%!%8~02TO2O3SC!%8~'!#ZEE;S!vn'>f1!sh$SC4!vm08f0!%dj'p+03IO2SC!st%:i30!%bC%9pB21!+V1%!$1B-!$0R$!$0v$!$1B~B212li31!t]&8pB21!+W/$30Q9Ce!&,tY2kO2SC6!{n,2k!y_2!sH%7!y6,8!s/'9!{M02k!{84C:!{80!sk,!{,&C;!#4qGBiO2SC<!tr,Bm!tr2@}O2SC=!}>2C>!to0A2!to5?!#c{62O2SC@!tz3A!t\'uO2SCBQ8jQB}!t8'C!t81@!t85D!t87@O2SCE!t83F!~;,AEQ!}e+!#3N$AAO1SCGO1SCH!#4N7A!sB$IO1SCJ!#4I+SCKQ!~-$f>!}z&LQC8!~5$|QC2Q8sfI!s?&M!%9wx:<Q9i!%9w/1GO1!%D&'SCN!~xI!~r%C!%yU&:OO2SCOO3SCP!%;$0jO3SCQ!#31M1qQ:!/LO$SCR!w;$>QC4!t0&S!z}3!#3=2!s]$!+\k$:i32!}^%5!}X%2p!#3C2!~A%!#3C~!#3C3p!#38,i33!to&!tc$!+c6$3!%w{&2Ug02^<SCUQ2=O1SCVO2SCW!ux$e!#@4qBdQBjQBnQBpQBrQBvQByQ!#:~-B}QB~QC0Q!#:,3Q!#9~]!%@'-!#9~D>|!y]JSCXQ1eQ!%?Z$0!#ob'!+[E$XO2SCY!y[1SCZf!%?Z/3@O!%uT$:p!#9g~!#9gIp!#9\/;eSC[QAPg02^\SC\Q2AQC\!yK&1YQCUf0O1O2SC]!yB$i341npB0134SC^!yOTC6QC9QC:Q!#8vCC<QC>QC?QCAQCBQCCQCDQ!#6F4!#5Z&Q!#5S3Q!#5L]!%G]-!#4gD>|!$KQ&ZO2SC_O3SC`Q9fQ!#4YKSCaQ1eQ!%FY$1>QCY!sr$!#4N3SCb!yq2?!yq0!#4C~!#4CWp!#484!yk$Q2AO1SCcO2SCd!u]$SCeeg02_;SCfQ1mQA`O2SCgg02_[SChQ2AQA_O2SCiO6SCjQAPQ!zl+!&SM$CWQ1YO2SCk!s4$]Q2U!#Qr&34!$&`_X!$&`%HO3SCl!$&c2Y!#zy/SCm!$&fY!#@3$nQ8jQC!#@~'o!#?l/C!%>A3SCp!#?l5CHO2SCq!#?l2r!t8'@O2SCs!#B\+AC!#JU+!#~Y'SCt!s/'u!$#vD!{\$vO1SC!#L|$C!#L|4C!#L|6CxO2SC!#L|2C{!$#v5fp+0!,b2$!#X%'C|!wC$SC}!s{&C|!$#y:hp+01!%0~/!$#y5SC~!+ow`Q!+n;-!+o}U!#A$$!+oH'>0O3SD0!%|@G!s[%D0QC_O3SD1Q9fQ!#Mn+7!%_`O!+oL'CSQ1>f!&6f%D2!#;E%>QD2!#5D$D3QC4!vd0!+oR?p!'un$SD!$P\~!$P\W!s+${!s+$|Q8bQ!#3L%d!#3L%eQCgQCiO6O=QA\QB\QB`Q!#[B,!#\P$B[!#[B+X!#B4~!#B4~!#B40!#U4_;8O2O3SD5!#U4[;8O2SD6!yv1Q!#Tz&p!#B-~!#B-V!u0%;9!#G{V!#AR~!#ARm!#O;PD5QCOO3SD7!#AGOQ1eQ!#No'D6!#No$D8!#AG3Q!#N]&p!#A5~!#A5n;9QCVO2SD9!#N:%C[Q!#@]7D9!#@]$D:!#@]%;9!#@]cClQ!#@,UCnQCoQCpQCrQCsQCuQCyQ!#=8'C}Q!#;{~!#;{F!ys%!#;mI!#;_$!#4A+!#;_YD8Q!#;U&D3QD6!#;J8Q!#;/~!#;/h!yv&d!yv&!#;/2^QB_!#;//<Q2=QB]!#;/+T!#;/~!#;/~!#;/n;!#;/$;!#;/\;O2SD<!#;/~!#;/u<!#;/~!#;/~!#;/t;!#;/%=!#;/]<!#;/%>!#;/~!#;/~!#;/-<!#;/%?!#;/B?!#;/%@!#;/&<!#;/~!#;/~!#;/~!y{$=!#;/T;!#;/b>!#;//<!#;/~!#;/~Q!yv&d!yv&!#;/-!$'K-!$'p%!#:~+S!#:~~!#:~~!#:~m2!&oi$DA!#}=\ZO2SDB!#:~~!#:~n9@!#:v~!#:v~!#:vrA!#:v%C!#:v]B!#:v%D!#:v~!#:v~!#:v,2[!#:v%E!#:vBE!#:v%F!#:v%2[!#:v~!#:v~!#:v~!y{$C!#:vTA!#:vbD!#:v/B!#:v~!#:v~Q!yv&d!yv&!#:v,!'-j%Ae!$@|$gQB>!#;1/8Q2AQAf!#;1'3n!#;1~!#;1V!&yw8=aQ9TQ=b!'4[0>O2!s71;O2Q!'4^$Q!'4W0SDG!{B,!'3793O2SDHf5Q!'4>0!sB$4O2f5!'2o-f!,cz'O4SDI!$/{C!'/zV!',T$!&B%&!&;l:7O6SDJO7SDK!$oGB!'+gD!'+/D!''6[!'&a<8O6O7SD!#@<_7!#@<$M!#:K'!'&qN!s+$!-7k$!$[<$!17U$!$gA$j!'%I9{Q!'$S'2!&}U$DN!'$V$0O2f5O2SDOQ!$+r$!s3$PQ<9Q2FQ>5!s6%!+T3$xf:O2SDR!#Ao+5!uC%!#tS/!s+8!'$LB!'$-%!%KA'AOO1SDS!$=b$DTQ>:!&~u>DSQ12p+02bp+03@p+03Ip!'PM&_O<SD!,k6$!#WO~!#WO^28!#WO~!#WOk!#5EHg!#5=0<!#5=<V!#5='!#4C[DJ!#DTA!&Fs$x!#<|'SDW!#4$~!#4$&!#6'@uQ9f!&P4+SDX!#4wd!#4@J!#G]%M!#|u%Y!#G]1!#4:~!#4:&f5Q2Ff0QDNO2O2SDZQ!#3v&f5!&Rc$D[!#4'%6O2SD!$Wq$FQ1zf6O2f;O2SD]!#Fm%1>f6Q27O2!$3X5!#4@p!$UL1dO3SD^O1SD_O1SD`!'5B'82Q>9Q!-Q>'SDa!#4h?`!#4h%ep+03Cp+03Lp+03Pp+03Yp+03bO=SDb!wB$!#KL~!#KLq8QCcO2SDc!#KLBc!#KL%d!#KL&8!#KL~!#KLf!'>t>!#5b2!'Q{'f!#5e&!&xL$O2!#5g7e!#C~>!#CH$f4Q=l!#Cy,=kf7!#Cr2!sb4=j!sK/!s20!'RF,O4SDf!$MH`!#@}$!'I>$TO2SD!&k5'Dh!#61_!'/v$=!-?e&SDi!suC!#OO9:=!#7BA}Q!&m=-O7SDj!#DsY!#Dp99O6SDk!#:UG!'OE$}Q=wO3SDl!tb-m!#9w`z!u[0SDn!wcg!'Nr'Do!su`!'ML%!'Ng'Dp!wGZ!zjM!1su%!'RSB:!#Is$q!t^D!'9kUDgQ!'9f1Dr!t6+!#W\WY!#W\TM!#W\,O!'OVU!#>O9d!s+$e!#>[E!s%$!#>&$3O2SDs!$C>$f7O2SDtQ!'sX'3!-6%$!#Xp$f6f3!#?1$uQ1{f:Q2Ff3Q82f7!#LZ%v!sD%wQDP!sv&:O2SDx!#?L%!s3$yQ1{Q<8f?O2SDzQ1xQ1ef;!'</1D!'y]+Q1>f9Q2!tg$|!#?d$1>f:!$?1%}!$?1+}!$?1%~QD|!#MBG!#@@Z!'O$-!#@LAbO3SE0O1SE1O1SE!-1O%E3QDap!-/F$!#@831yQ!sS%4QE!'NB-2fwp+01Up+02ap!,1:%3Ap+03Jp!'wn&`p+04\OBSE!#jp,!#]F~!#]F]!#?p$d!#?p%!$,G1AhQB=g02`k!#];$!#]2'j!#@q5!+#{'C!'=D$!$E>%E6!y3+12Q;!yP$YO2SE!+ey%!sZ3!'`S&:R!$rF%E8O2SE9!sl/!sK&P!sF%:!sy+;!'s`$!sv8!s%&!&8E$!t$&<O2SE=!t$6!s%%F!sP,>!t2+?O2!#C:~!#C:~!#C:B!#Qn+SE@!sP&!s//!#CB'!sN$!#R+'!#A|C!#ADD!#@o[!#?>@m!#>7/!#AAG!#`b&!'i>[!#@{CgQ9fQ!#@m,!t6C!$d9-!v\:!#?hC!#?;D!#=}D!#=7,!uq:!$S&W`!#=NM!$SQ+~!'ov$!$fw+7!tcu!t<+!#cO$E8!%Qz$!tvO!s`&:O2!t~5!tgm<!tg\>!tg6!#AF~!#AFFDsQ!#A2':Af3!#A'&2O!%PT$!#A$$4Q!#@v$Q!#fF$4O2QDxQDyQDzQD{!#9O+!#@I&!#:&$A!#@+$EBQ!#@B+f:!#:4$E!+eS$!s`+EB!sC%!xf$!sR,E:!sR,!sO2<!sO1>!sO+!#A?~!#A?9!#@l?!#@d%!';P,!#@dM!xf$!#@a~!#@a^!#?7+dQE6O2Q!#?M1dQE9O2Q!#>h-dQE=O2Q!#=o&!#A9+7QA\QAiQB<p+03f!s4$kQB;!#w]/!%S_6@9!$bp$!#Ad&b!#wp~!#wpl!#w/,!#hpD!#u%~!#u%N!#tJ`JO2O3SEC!#5S&!#5Ef!#59?DO!#f}%DQQ!#sa1JO!#samQ!#rb~!#rbfK!#rb~!#rb~1eQ!#r%O!#q8~!#q8+!#pc~!#pc8EC!#pc$EDQ!#pc~!#pc6!#pR'D[QD\Q!#p,1J!#p,|Q!#nY~!#nYxK!#nY$E!$;#BE!$;#%E!$;#'K!#RE~!#RE~!y9$e!#QV~!#QV5!#jVD!#i<D!#hgD!#OP~!#OP7!#KkV!~p%!#eaO!#<p+!#KA~!#KAIDuQ!#dk$!#Jo-!#d71JO2SEG!#3n$!#Ji&D~QEG!#Ia~!#Ia6Q!#bB~!#bBhE!$@b'KO!#bB5mQB:!%dQ12QO!%dQ$!%cj%2WO!'xy$~p+03^QAlf>Q2Q!%a`'\QAoQB9!sl3Y!sl2]!sl/ZQAnf>Q2Y!sl/qQB8!sl3_!sl2!%t~&!sq,VQApf>Q2_!sq/sQB7!sq3c!sq2e!sl/RQArf>Q2c!sl/vQB6p+03N!s4$wQB5p+03J!s4$yQB4!%`y%!%b:'!%tO&!%u@$!t'$v!#KD~!#KDYQ1!&b+~!&b+>!#JCN!#@n$H!#4vGEH!/%0/O!&bT[!#J1'!%0c%E!,Ga%EI!xC+!#3:7if0QDTQDSp+03_!#TZ$!$L],!#Iz~!#IzS!%f?&\QA{QB3f1Q1eQA~!'uO&yQB1O1!{8&;jQ1q!,j[$!{7'f0!%iR&!0FB0EJf4!'th$;R!'Yj$E!1>_$!{gq!%U~%!'UO/@!0Qp%1zQ!%VY/!&aq2A4!&aQ?!&@I/!sC$!t:%x!t:/A=!t:,!%V['SEK!t=7C!t=AD!t=2!}z+Ct!%W?+CJO!%W/6C!-y0$EL!zS,!$ck>1!$W1@!#c<E!s/+!sv%!xe,MQ9gO3O3Q>J!sI'!sX'EMO3!sD%!}{'!$V[K1!&J4$>f0Q1>!t='f!t?$NO2!#>I%0!tV,!&uD'!#=\'f0fKQ2sQD_O1O!%O\~!%O\^!u]'Q2sQ@CO1SEO!uf/!#eL%>Q1>QEO!w</P!sB$3!+$</@JO1SEQ!sg/3O2SERO!+$6<@KO!+$%&ES!#5B%S!+$%/p+03EQER!}~r@~QA6QA9QA;QA>QAFQAJQ!&F;'!%kA'A!/68+!%Eq+!|+,ELO!%pAB!/ze$E!0q>%!|9d!#;A8!&v<]i!+^S&g!|>$!#tH5!#<:aEMQ9eO3SEU!#<:HUQ9i!$9L-!$aKO!#A<,82f!&TT-!&?+/!}{%qQENf!#kf0!}u-!&Hv5!u=$V!zp$LfJ!&Hp-!~4~!~4T!}i,Q!#4O,3O2f0O!vX%N!}C8g02bKQ@Bg02cbQEPg02e:SEW!#<^&!'8M1Q2M!s:%2B!s-$g02fKQ!&$b%!s6%g\!~K1!2/4$EOO3Q!'#`$O1QEWQ1>Q@!'9z&g02h!sf+j!t$+kY!s0$O9O2SE!0zG1!s6%!#4?$SE!&Ea%E!0zG&!#4#93:!t]$SE!1Gz1!s6%!ss'!&Dt%E!&Dt&ei352Hj!w-$5pB0!s+&20!$ew$!s$=!y]+QA]O3g02m0SE\p!&Dt&2O6Q1pQ!&Dy%fOQAaO4SE]eQE]g02nHQ!&L/%fPQAUf0QAPQAQQARQAQ!uS$BQAY!#60%}!#J5&!%c4&1Bf0!#J,y!#@0%g!#@0-B!+4T+!%}K/!#@,2@}!#@,?!%rP/!#AD,s!t:0u!t:,z!#BX>=!t:@!%|9+!#AA2EK!#8;+A8!#8Z+q!#7qB!#LVg!#5~>?@Q9fQ!#Kg'!#K6R!yK%!%i2$Z!#5Y7i!#y?$E2p!+M;$!st$!#@Q~!#@QXBRf7O6!|n-SO3Q!|i%IQARO2O6O6!&jHTfSQ!'Q|/4I!&O?5KQEQO!&V&2E^!&r5R!&Pd/LQ3:Q@IO1O4!#>x$!0Zs0E`Q2hQE_O1SE!0ZsEQE^!&k8,E`QE!0Zq1!tJ0M!tJ$KO1O4SEbQ39!tq,EbO3SEc!sA%d!tw$!&kT5!t/%3Q3=Q!sK6O!$%D'!&kT8!wlVT!wl2J!wl6LQ2sQ!'1y&!wq1!07'KEcO1SE!&x~/SEg!wQ$fO1SEh!wQG!06t-EgQ!s[$!wQ;N!wQ$M!w6%i!wQ1!07,$4SEj!w{$!wN7!t+$!wN%!sK5!wNA!&s\X!0Yu-4!0YuK@MO1SE!'j&0El!vu$kO1SE!'j&H4!0Yh-ElQE!'j&44!0Yh&@NO1SEn!v^%o!w0$!v^7!sk$!v^%!sK5!{-Cf0!{&PV!{&2L!{&6N!{&$O!{&7p!#3u_OQEn!#3p&q!wN1r!wN$qO1SEs!{EG!1$y-ErQ!s[$!{E;P!wR$F!wM%t!{E1tO3SEu!sA%!tr%!wh7!t/$!wh%!sK5!wh;!w[MW!w[2M!w[6O!w[$G!w[7w!'dA4!35i,!#3tCuO1SE!']h0Ey!wU$xO1SE!']hEQEw!wU/yQEz!wU>Q!%q{2Q!#3i&{!wb1{!s>'|!x4$f4!w_5!t9$!w_%!sK5!w_9!#3yXP!#3y-O!#3yKRO1SE}!vz1~!vz$}O1SF0!#3yHO!v|/~Q!s]$!#3y1S!'/b5SO3SF1O1SF2!vf$F3p+04R!{G7!s{$!vf$!sK6!#41F!{KEY!{K2O!{K6Q!{K$S!{K6F4!{K15!{KQ!#4=7R!~v$R!#A4'F5!wo0F6Q2hQF5O1SF7!{kFF!-9d-F6Q!s[$!{k;SQF2O4SF8!{Y0F8O3SF9!wt%:!wO%6!wt4!t&%!wt%!sK5!wt3!w_DZ!w_2P!w_6R!#Qh%F!&p4%!wd3;!wd16!wd'2!wdHF9O1SF<!wD1=!wD$<O1SF>!wDG;f2!wD,=Q!s[$!wD;T!|93!,^J$4SF?!wV1?!s>'@!w{$f7f3!wS3!t9$!wS%!sK5!wS1!#4%XT!#4%-S!#4%JBeO1SFA!vr1B!vr$AO1SFC!#4%HS!{:/BQ!s]$!#4%1WQ39QBq!vF%Dp+04V!#3i5!sc%!vF%!sK5!#3iF!{#<\!{#2R!{#6TQ2sQ!&Vf$!zz3E!zz18!zz'4!#3`\UQ3:QBb!#3`+F!wN1G!wN$FO1SFH!{BGEf4!wL,GQ!s[$!{B;V!tJ$!%>S$FI!{51IO3SFJ!sA%K!tw$!-Iq$!wp1!t/$!wp%!sK5!wp'!wS;]!wS2S!wS6U!wS$f!wS7L!wS19Q2Rf1O1f5!wS41!#3O6JO1SF!0aR0FN!w3$MO1SF!0aREQFLf5!w3,NQFO!w3>WQBqO4SFP!w-1P!#3=&Q!{P%:f6!w'3!t#$!w'%!sK5!w%&!#35WX!#35-W!#35JA0O1SFR!vX1S!vX$RO1SFT!#35HW!#35-SQ!s]$!#351[Q39QA<!v>%Up+04Z!#356!sc$!v>%!sK5!#35E!zZ7_!zZ2U!zZ6W!zZ$l!zZ5!zW1;Q2Rf3O1f7!zW44!#3+JYQBt!#3#&!-?R0FW!w@$VO1SF!-?RE!uE&V!uE6XQ2sQ@|!uE5f8!wo,WQFX!{K>ZQBwO4SFY!{K1YO3SFZ!x6%[!uF$!-L>$!x61!t&$!x6%!sK5!#3Q+!vY%5!~27ZO1SF!+/;/SF]!v>$\O1SF^!v>LW!v>6YQ2sQA!#@b5f9!v>,]Q!t4$!v>;[QA<O4SF_!v>1_!~c'`!z~%>f:!v;3!t#$!v;%!sK5!~a]!/;e-4!/;eKAGO1SF!->H0Fb!w/$aO1SF!->HH4!/;U-FbQF!->H44!vG$Cw!v<%dp+04!/;C6!sc%!v<%!sK5!~aF!ua%7!}EK\QA?!}E'e!u|/!uy$!-=m$!z#IZ!z#6\Q2sQC!#Tn5f<!vM+!tnA]QAB!tn'!#aS0Fg!tq$fO1SF!#`v>^QAHO4SF!#`q0FiO3SFj!wT%k!t8$!-NL$!wT1gQF!#`t%!sK6!}}'!u}0[!u}6]!u}$I!u}6=!u}5FjO1SF!-=`0Fm!ub$lO1SFn!ub>_QCwO4SFo!ub1o!}K'p!yh%Bf>!u_3mQF!-=3%!sK6!}I[!/?I-4!/?IKE0O1SF!#^i0Fr!uw$qO1SFs!}II!/?9-FrQFs!}I5!/?954c!z&%t!vO%up+04!/?<6!sx%!vO%!sK5!}^F!yK0]!yK6_Q2sQ!$-T$!yK2?!|JJaQ3:QAN!#H_+!+>v/SFw!vr$vO1SFx!yk>bQ3:!w[$O4SFy!yp1yO3SFz!sA%{!tB$!-OM$!vJ1wQF!2f`%!sK6!#;Q%!{h/zO1SF!+7<0F}!t{$|O1SF~!t{>cQFtO4SG0!tv0G!/#}$4SG!zI$bfFfB!ts3}QF!+6t%!sK7!{fX!+e0-4!/B2V4fO3SG2O1SG3!v,0G4Q2hQG3O1SG5!{vI!/B5-G4Q!s]$!{v2!/B554g!yQ$G6O1SG7O4SG8!tf$!{y6!s{%!v`%!sK5!#:YF!{7CdQ3:QD^!{7+G9!#:P2G!$r:%!y4:e!{1$V!xy%:!y91:O3SG;O!'R`%d!-Q=$!uW0!tk+G;O1SG<!tK4<O1!uv%!tK8fQ3:Q!x;%=O4SG>!tN1>O3SG?!tN'e!-Pi$!tN&>YQAQQG?QAQ!vD&A!2V~-G@QA!#FJ>h!xC3!/BR$GAO4SGBQ39f1!tF'gfKfG!tF'!wb$}f1QG=!#~/%fQG=!$/r$!wr-G=O1SGC!v,4C!wR@gQG6O4SGDQG7!tJ%ffJfF!uj2!v>,DO3!s7$!z&%!uh$!w2=i!uh3!/Af$GEO4SGF!uh0h!-NJ$!uh36!uh&!tu$!uh$!xr2!{x$G!uk4G!xr4!w$$QGAO1SGHO4SGI!w/4Q>Yg02oj!sX%O2SGJQGIQGJ!w-1EO1SG!-nh0GL!tD$KO1SG!-n1$f1!uf$!-O>$!uL-~f1!y'2GHO4g031;SGN!s8&AQGHO3!xN3!u1$O!ua4O!xN3!w@&9!tx&PO4SGQ!w&4Q>YQGJ!v>-FQGPO4!ud$!w&1!x22j!x2%RO1SG!+`_/SGT!t_$SO1SGU!wE$!u|%jfNfJ!u|4GQQ!ug%iQGEQGP!ug%!yn%LQGM!x-1!sn$!uK$R!yI'!v{0!zg3!s^1GRO4!zw-fF!#8?+!}l'!#7b7!zG&=QGR!zG&!sr$!zG+fE!so-TQGU!so;g032WSGV!#:]U!+_i-4!+_iV4nO3SGWO1SGX!wv1Y!wv$XO1SGZ!#:]H!+_i-GYQ!s]$!z92!+_i54!+_i+G[!t`$!#:W6!su$!#:W$!sK5!#:W@fNQGV!vqMk!vq/j!#YT0P!#r<Xp+04mO3SG\O1SG!0=&0G^!w-$]O1SG!0=&H4j!w-/^QG!0=&44n!w-&GW!vy'`!tS$fQ!vy5!sh$!vy%!sK5!vy9fJ!vq$!vhB!+cf-4!+cf1O!vh'K!vhTlO3SGaO1SG!+/3/SGc!vh$bO1SGd!vhIifK!vh,cQ!s]$!vh2!1??&G\!vh'e!tS$!-ZC$!vh1!sh$!vh%!sK5!vh1fFQA\!vW;!/T4-4!/T4$SGf!vZ+NQ2RfFO1fJ!sA&g!v]/F!v]BkO3SGhO1SG!+-z0Gj!v]$iO1SG!+-z;SGl!v`1hfJO3SGm!vc'jQG!+/$5!/TU&G!3A\&Gn!tY$fOfK!v>'SGo!vf'!sk$!vf%!sN7pO2SGqO2SGrO2g0331!vd,!vE-r!#e+1h!#O$5!/T7&Gh!#y67Gs!zt%GgfnfB!%:-$GlQGr!'`N$GmQGqg034=!v,+QGsfJQA\Q1k!,Op-4if0O1Q!,Oh$SGt!sB+!tj&j!tj6l!tj'\!tj5SGuf1O4Q!,Pa3P!tG'!$Nn$2Q!,[>,!1?41Gv!sO-YQ!,RH,!,[g$O1SGw!1?&-!,Ru%!tM$!'G4%Gx!1?61SGy!sY+g035ZQ85O1SGz!sc&3O2SG!2c4%G{Q1>QGzQCUg036lQ!1`]&G|O1SG}!|@&1SG~!tx-!%B&&!sv%4O2SH!1B5$QH!1B6&O1SH1!sY-I!sY05O2SH!uc&H!$U=$!sG'@!'_|&1SH3Q1wQ!-K~'1>!18d+?^O2!sr&6O2SH!'I\%H4!sL013!4Lj$!sw$!sl6;ZO2Q!sb;!2SO%!tX%5!uA,!%@s'!tM%7O2SH!38C%H6!~N$!sG'!1bb+!sm'7!z0/51!z0553Q!,0135!/J'&!z=-SH8O2SH9f8O4SH:!st$f8!$wx$1!$PJ'!s+J!zq&Gtg0389QGu!{u'f1f0!,nk%N!s+$!sN%vQGwQGyQG~QH1QH3QH5QH!$xv$n!tX+Q1!,z1$nf0p+052f9O1O3i361opB0136Q9r!sV/O2QH:g039A!v9%1YQH9f8!$U?w!$cd35A!w%+!'U}<5!1#8'Q!$dY?5CO3SH;O1O1SH!&V\00!+SKB5DO3SH=!sb%>f!+SHDH>!t/0!$V_+!'-R'!tX%!uR73:Q!t9%!uJ:!#DS05EO3SH!28i$1SH@!uOF!sg2FO3SHA!sg'B!uTG!&FC2!+`y3HB!u1GGO3SHC!ua'!sx'SHDQ!'K@1!sK%SHE!xSDHO3SHF!sT%!%/W,!$j1;CXQ!'A=3lO!'A=~!'A=a!%;f,!'@e~!zl%H<!z]/H>!wE8H?!x-1!z6<!y{%SH!,P-FHH!|O:H@!ta%HD!{F?!xq%O1SHI!t;GI!{6DI!{6GIO3SHJ!tH'!1%;,!{64!1Ix$H!$r>C5JO3SHM!sT%NO2SHO!{92!&ZQ:CaQ!'Bc3kO!'Bc~!'BcpCeeQ!'B@$H9O2SHPQ!'B;$!#<P$QO6!%r?0!#C5,!#>?$!s[$!1Uq%HRQC]!#>'$pB0134g03:LQG|O!1T{&G}O2!%DxY8xp+02E!'BY$25!+F;32F!+F;fHE!}@0G!yO2HL!}6@H!1Oj@HO!|y9K!#:;8!+Zt%!{xG!27F&1!#:5T!/-W&1SHS!}zGS!}z:!'Bx,2Sp+02!0+K/SHT!+Cp-HT!'Bu92Up+02!$ee/!+Cp?!s%%!$|Y3!&7q,DHf2!&7e,!&U0,!$|}C!&-S8?0O6!%GeCh!%H/M!&/c:!$~L9!,|uGC`!$|h+6!%GjR!vw,?1!,]o+Ds!#U6%4!,^042!&,z%1XO2SHU!/g{$q!4s,$HU!$nZ%O2!1OK4!s+/!%Fy1!$}R65!2;e%!#4'%SO!%i6,Qp!+K&%5I!${g%!%G7~!%G7]i374cst!sL$37!#6R58O2SH!+D/%HVQC!#Pa%eQHPQHQO6O7O6i382H!x&$38i392H6!s2$9i3:2H!$zs$:i3;2H4!s2$;i3<2H3!s2$<i3=2H2!s2$=i3>2H!~M$3>p!#LY,O4!'|H$\QGoQGpf2f1!${R0i3?3Epc!u;$?i3@2Px!s2$@i3A2P!uS%!vu$3@!s2'0!s2$013A!064$n211100001012!s/$!#4#%Ni3B3MF!#9<$B!sS'0!sS:!sL$?!sLCi3C3MS!sy%C!tNC!s+$1!sy712P!sL12!sLH3!sL=i3D1e!vA$Di3E3HOp!s3$Ei3F3HM!s3%Fi3G3Ph!wz%Gi3H2Pv!s2$H!s~+0!um;I2Pb!sR$I!vAEJ2Ph!sR$J!v@=i3K1a!td$Ki3L3FR!yT%Li3M5R0_2!w%%M!t;EN5R0_18!sU$N!y$EO!t+$!{M%O!sUEP3MS!th%P!sSEQ2!u<&Q!x<?!wi%R2WN!s2$Ri3S3Hby!s3$S!s+%i3T3C!s9&T!s+5i3U3Min!s3$Ui3V4Hh!#Bt%Vi3W2_H!tS$Wi3X3Hv!t`%X!vg?2!u4$Y2Zp!sR$Yi3Z3DP!{x%Z!y1E[3AmP!sS$[!sSE\4HL3!xK%\!sTE]3Hxe!sS$]!xxC!s+$O!yFE^3HPL!sy$^!sSE_2H!sR%_!sRE`2H!u|%`!sREa4FpPs!sT$a!ynEb3Fp!t%%b!u|H`!z=?!sL+_!zcEc4T14!yW%ci3d4T13!|H%d!x%Ee4T13!#3q$e!v/Ef4T!#>}%3f!ziEg3V!#3#%gi3h3V!~]&h!tdEi3V!~[&i!t5Ej3F2!ut%ji3k2F!#;K$k!t4El2F!#;k$l!upEm3F2!t#%m!sSEn3F2!t$%n!sSEo2F9!sR$o!sREp2F!vb%p!sREq2F!xF%q!vaEr3DS!#5>$r!$:7W23!#sJ,22!#~XU2!-R'$H!2kR0HXQ2hQHWO1SHY!#vcG22!#zM,HXQ!s]$!#r~026!#~U426!#~U'HZ!t]$!#~U5!su%3Q3=Q!sK6!#Ft$O!$:-;ei3s3Df!w,%si3t3Fa!wg%ti3u3Fa!|9%u!zv?2!#A8&Wi3v4Am_S!s4$v!x|Ew4Am_Z!sT$w!sTEx4Am_!t8%x!sTEy4Am_F!sT$y!sTEz4Am_C!sT$z!zXE{3CN!|Y%{i3|3CN!vQ%|!~<E}3CN!vq%}!vqCi3~3CS!t5%~i403CS!t5$40!t5D413C!#E?$41!uDD424Csp4!sT$2i434Cs!-|_$43!t7E44Cs!-}C$44!sTE54Cs!-~#$45!sT'1!tf<63Hin!sS$6i473Hho!s3$7!x<D482Hb!sR$8!sRE93Hnc!sS$9!sSE:2Hh!sR$:!sRE;3G!#R9$4;!ub?!sS%<3G25!sS$<!t$E=3G2!w:%=!t$E>3G19!sS$>!sSE?5CP296!sU$!#L>D4@3Hlf!sS$@!sSEA2T!}E$4A!sREB2CL!sR$!#N9Ci4C2HT!sR$C!sRED2HV!sR$D!sREE2H!t~%E!sREF2HM!sR$F!sR?!{=%G2H!{i%Gi4H2B!|y%Hi4I2HO!s2$Ii4J1!su%Ji4K1R!s1$Ki4L2I!t@$4Li4M2bx!s2$Mi4N4FpOspB214Ni4O3FpO!s3$Oi4P4FpN!sA%Pi4Q3FpN!s3$Qi4R4FpC!sA%Ri4S3FpC!s3$Si4T4FpZ!sA%Ti4U3FpZ!s3$Ui4V4FpS!sA%Vi4W3FpS!s3$Wi4X3FpF!s3$Xo").
Qed.

  (** bits < 3 and no input: up to in() *)
  Lemma ol_call : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    olr bx I0 R M -> ir_bits (w_r (b_w bx)) < 3 -> ir_have (w_r (b_w bx)) = 0 ->
    exists R1, mstepsF s6a_segs RNG (mkst R (zw tab_O) M s6a_rom) (mkst R1 (zw AddrA.f_ib_in) M s6a_rom)
      /\ oll bx I0 R1 M.
  Proof.
    fp_ctx v C RNG FP.
    intros bx I0 R M (HM & HF & HV & HT & CL & TF & Hlf & CP296 & G19 & G22 & G25 & G27 & Hh & Hnc & Hb & Hho & Hin) B3 H0.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_NF v C) as (CN1 & CN2 & CN3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR in *.
    assert (N47 : bc_NF v + 64 <= 2 ^ 47) by (clear - Am_N; unfold amem_rng, SHB, HIGHMEM_LO in Am_N; lia).
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F20). pose proof HV as (V26 & V18 & V21).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    rewrite H0 in V21.
    destruct (tab_o_call RNG M R FA (bc_NF v) (bc_CP v) (ir_bits (w_r (b_w bx))) F9 F23 V18 V21 ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(tb_fs) ltac:(tb_fs) FpF) as (R1 & MS & R1_10 & R1_11 & R1_1 & FR1).
    exists R1. split; [exact MS|].
    unfold oll. split; [exact HM|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
    split; [exact HT|]. split; [exact CL|]. split; [exact TF|]. split; [exact Hlf|]. split; [exact CP296|].
    split; [lia|]. split; [lia|].
    split; [exact H0|]. split; [lia|]. split; [exact Hho|].
    split; [rewrite FR1 by reflexivity; exact V26|]. split; [rewrite FR1 by reflexivity; exact V18|].
    split; [exact R1_10|]. split; [exact R1_11|]. split; [exact R1_1|].
    split; [rewrite FR1 by reflexivity; exact G19|]. split; [rewrite FR1 by reflexivity; exact G22|].
    split; [rewrite FR1 by reflexivity; exact G25 | rewrite FR1 by reflexivity; exact G27].
  Qed.

  (** the loop *)
  Lemma tab_oloop : forall (k : nat) (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    olr bx I0 R M -> is_ncode (w_s (b_w bx)) - is_have (w_s (b_w bx)) <= Z.of_nat k ->
    match lenlens_while1 k (b_w bx) with
    | ARun _ w1 => exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw tab_O) M s6a_rom) (mkst R1 (zw tab_X) M1 s6a_rom)
        /\ ib_mframe v M M1 /\ olx (bset_w bx w1) I0 R1 M1
    | ALeave w1 => exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw tab_O) M s6a_rom) (mkst R1 (zw AddrA.f_ib_in) M1 s6a_rom)
        /\ ib_mframe v M M1 /\ oll (bset_w bx w1) I0 R1 M1
    | ARet _ _ => False
    end.
  Proof.
    fp_ctx v C RNG FP.
    induction k as [|k IH]; intros bx I0 R M HO Hk.
    { exfalso. destruct HO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hh & _). cbn in Hk. lia. }
    pose proof HO as (HM & HF & HV & HT & CL & TF & Hlf & CP296 & G19 & G22 & G25 & G27 & Hh & Hnc & Hb & Hho & Hin).
    assert (Hlt : (is_have (w_s (b_w bx)) <? is_ncode (w_s (b_w bx))) = true) by (apply Z.ltb_lt; lia).
    destruct (Z_lt_le_dec (ir_bits (w_r (b_w bx))) 3) as [B3|B3].
    - destruct (Z.eq_dec (ir_have (w_r (b_w bx))) 0) as [H0|H1].
      + (* in() *)
        rewrite (ll1_leave0 k (b_w bx) (b_w bx) Hlt (tb_needbits3_leave (b_w bx) ltac:(lia) H0)).
        destruct (ol_call bx I0 R M HO B3 H0) as (R1 & MS & HL).
        exists R1, M. split; [exact MS|]. split; [apply ib_mframe_refl|]. rewrite bset_w_self. exact HL.
      + (* a byte, then the trip *)
        rewrite (ll1_trip0 k (b_w bx) (pull1 (b_w bx)) Hlt (tb_needbits3_pull (b_w bx) ltac:(lia) H1)).
        destruct (ol_step_b bx I0 R M HO B3 H1) as (R1 & M1 & pc & MS & Epc & MF & Pr & Px).
        destruct (Z.ltb_spec (is_have (w_s (b_w bx)) + 1) (is_ncode (w_s (b_w bx)))) as [Lt|Ge].
        * subst pc. specialize (IH _ I0 R1 M1 (Pr Lt)).
          cbn [b_w bset_w] in IH.
          assert (Hk' : is_ncode (w_s (ll1_w (pull1 (b_w bx)))) - is_have (w_s (ll1_w (pull1 (b_w bx)))) <= Z.of_nat k).
          { unfold ll1_w. cbn [w_s is_ncode is_have iset_have iset_lens pull1 wset_r]. rewrite wrap32_id by lia. lia. }
          specialize (IH Hk').
          destruct (lenlens_while1 k (ll1_w (pull1 (b_w bx)))) as [[] w2 | w2 | rc w2]; [| | exact IH].
          -- destruct IH as (R2 & M2 & MS2 & MF2 & HX). exists R2, M2.
             split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS MS2)|].
             split; [eapply (ib_mframe_trans v); [exact MF | exact MF2]|]. exact HX.
          -- destruct IH as (R2 & M2 & MS2 & MF2 & HL). exists R2, M2.
             split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS MS2)|].
             split; [eapply (ib_mframe_trans v); [exact MF | exact MF2]|]. exact HL.
        * assert (Eq : is_have (w_s (b_w bx)) + 1 = is_ncode (w_s (b_w bx))) by lia.
          subst pc.
          assert (Ex : lenlens_while1 k (ll1_w (pull1 (b_w bx))) = ARun tt (ll1_w (pull1 (b_w bx)))).
          { destruct k as [|k]; [reflexivity|]. apply ll1_exit0. apply Z.ltb_ge.
            unfold ll1_w. cbn [w_s is_ncode is_have iset_have iset_lens pull1 wset_r]. rewrite wrap32_id by lia. lia. }
          rewrite Ex. exists R1, M1. split; [exact MS|]. split; [exact MF|]. exact (Px Eq).
    - (* bits >= 3: the trip *)
      rewrite (ll1_trip0 k (b_w bx) (b_w bx) Hlt (tb_needbits3_noop (b_w bx) B3)).
      destruct (ol_step_a bx I0 R M HO B3) as (R1 & M1 & pc & MS & Epc & MF & Pr & Px).
      destruct (Z.ltb_spec (is_have (w_s (b_w bx)) + 1) (is_ncode (w_s (b_w bx)))) as [Lt|Ge].
      + subst pc. specialize (IH _ I0 R1 M1 (Pr Lt)).
        cbn [b_w bset_w] in IH.
        assert (Hk' : is_ncode (w_s (ll1_w (b_w bx))) - is_have (w_s (ll1_w (b_w bx))) <= Z.of_nat k).
        { unfold ll1_w. cbn [w_s is_ncode is_have iset_have iset_lens]. rewrite wrap32_id by lia. lia. }
        specialize (IH Hk').
        destruct (lenlens_while1 k (ll1_w (b_w bx))) as [[] w2 | w2 | rc w2]; [| | exact IH].
        * destruct IH as (R2 & M2 & MS2 & MF2 & HX). exists R2, M2.
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS MS2)|].
          split; [eapply (ib_mframe_trans v); [exact MF | exact MF2]|]. exact HX.
        * destruct IH as (R2 & M2 & MS2 & MF2 & HL). exists R2, M2.
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS MS2)|].
          split; [eapply (ib_mframe_trans v); [exact MF | exact MF2]|]. exact HL.
      + assert (Eq : is_have (w_s (b_w bx)) + 1 = is_ncode (w_s (b_w bx))) by lia.
        subst pc.
        assert (Ex : lenlens_while1 k (ll1_w (b_w bx)) = ARun tt (ll1_w (b_w bx))).
        { destruct k as [|k]; [reflexivity|]. apply ll1_exit0. apply Z.ltb_ge.
          unfold ll1_w. cbn [w_s is_ncode is_have iset_have iset_lens]. rewrite wrap32_id by lia. lia. }
        rewrite Ex. exists R1, M1. split; [exact MS|]. split; [exact MF|]. exact (Px Eq).
  Qed.
End TabMem.
End FXG.
