(*      SPEED EDITION 2 (           ,           ; proof only, statements and About SAME as edition 1         ): one symbolic step per sentence; the slow tauto closers replaced by `exact Hk` with the old tauto as the fallback; the store-range separation goals by sep_sub (chosen by goal shape: `clear - H; unfold sep in *; lia`), sep_solve as the fallback. *)
(*              the port with only its two zify flag lines made #[local] (the     's              ; the text's own proofs see the same value; its importer IffspecF sets no flag and saw the value true before and after). Published under the     's        TfA         *)
(*         (          ;                    from                md5         ): the footprint-form twin (normal mode):
   the Walk section over J6AF/IfCtxF.iff_preA RNG, the runs as mstepsF. *)
(*         (ASan (B) re-walk,           ): ASan inflate_fast against its contract (the twin of              ): the loop
   (trip_simA at the head +0x258, the loop test LATCH at +0x3b8, the exit +0xd9c), the run from the entry (prologue,
   loop, exit), the FPOST of IfSpeca and inflate_fast_spec6a_holds. strm->msg: on a break with a message the stored
   pointer is inffast.c's own copy (msgFA, MsgA.msgA_ok); otherwise the msg bytes are untouched. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InflMem InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require If6_6 If6_7 If6_run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InffastCtxa IfSpeca IfSpec6a InflRod6a IfShA MsgA If6a_1 If6a_2 If6a_3 If6a_4 If6a_6 If6a_12 If6a_13.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IfFpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF Require Import IfCtxF IfFpTacF IfShF Iff1 Iff2 Iff3 Iff4 Iff6 Iff12 Iff13.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : inflate_state} {c : icall} {r : iregs}
        {ZP S I0 P0 WB : Z}.
Context {RNG : footprint}.
Variable C : iff_preA RNG s6a_segs LFIX6a DFIX6a ROD6a_LO ROD6a_HI IMG6a_TOP mem sp ra s c r ZP S I0 P0 WB.
Local Notation X := (ffx_of s c r).
Local Notation IN := (arr_len (ic_input c)).
Local Notation ON := (arr_len (ic_outbuf c)).
Local Notation WN := (arr_len (is_window s)).
Local Notation LC := (codeptr_addr LFIX6a DFIX6a S (is_lencode s)).
Local Notation DC := (codeptr_addr LFIX6a DFIX6a S (is_distcode s)).
Local Notation LCN := (ctab_len (is_lencode s)).
Local Notation DCN := (ctab_len (is_distcode s)).
Variable A : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.ffshA s6a_segs mem sp ZP S I0 P0 WB (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) LFIX6a DFIX6a.
Let Hret := ifp_ret C.
Let Hzin := ifp_zs_in C. Let Hzain := ifp_zs_ain C. Let Hzout := ifp_zs_out C. Let Hzaout := ifp_zs_aout C. Let Hzst := ifp_zs_state C.
Let Hsc := ifp_scalars C. Let Hcodes := ifp_codes C. Let Hcodes_b := ifp_codes_b C.
Let Hwin := ifp_win C. Let Hwin_b := ifp_win_b C. Let Hinp := ifp_in C. Let Hinp_b := ifp_in_b C.
Let Hout := ifp_out C. Let Hout_b := ifp_out_b C. Let Hrod := ifp_rod C.
Let Hsp0 : AddrA.img_hi <= sp := proj1 (ifp_sp C). Let Hsp1 : sp + 240 < 2 ^ 63 := proj2 (ifp_sp C).
Let HZP0 : 0 < ZP := proj1 (ifp_ZP C). Let HZP1 : ZP + 112 < 2 ^ 63 := proj2 (ifp_ZP C).
Let HS0 : 0 < S := proj1 (ifp_S C). Let HS1 : S + 7176 < 2 ^ 63 := proj2 (ifp_S C).
Let HI0 : 0 <= I0 := proj1 (ifp_I0 C). Let HI1 : I0 + IN < 2 ^ 63 := proj2 (ifp_I0 C).
Let HP0 : 0 < P0 := proj1 (ifp_P0 C). Let HP1 : P0 + ON < 2 ^ 63 := proj2 (ifp_P0 C).
Let HW0 : 0 <= WB := proj1 (ifp_WB C). Let HWN0 : 0 <= WN := proj1 (proj2 (ifp_WB C)). Let HW1 : WB + WN < 2 ^ 63 := proj2 (proj2 (ifp_WB C)).
Let Hd_spZ := ifp_d_spZ C. Let Hd_spS := ifp_d_spS C. Let Hd_spI := ifp_d_spI C. Let Hd_spP := ifp_d_spP C. Let Hd_spW := ifp_d_spW C.
Let Hd_PZ := ifp_d_PZ C. Let Hd_PS := ifp_d_PS C. Let Hd_PI := ifp_d_PI C. Let Hd_PW := ifp_d_PW C.
Let Hd_ZS := ifp_d_ZS C. Let Hd_ZI := ifp_d_ZI C. Let Hd_ZW := ifp_d_ZW C. Let Hd_SI := ifp_d_SI C. Let Hd_SW := ifp_d_SW C.
Let Hmap_sp := ifp_map_sp C. Let Hmap_P := ifp_map_P C. Let Hmap_Z := ifp_map_Z C. Let Hmap_S := ifp_map_S C.
Let Hnin0 : 0 <= ic_next_in c := proj1 (proj1 (ifp_r_in C)). Let Hnin1 : ic_next_in c <= IN := proj2 (proj1 (ifp_r_in C)).
Let Hain0 : 0 <= ic_avail_in c := proj1 (proj2 (ifp_r_in C)). Let Hain1 : ic_avail_in c < 2 ^ 32 := proj2 (proj2 (ifp_r_in C)).
Let Hnout0 : 0 <= ic_next_out c := proj1 (ifp_r_out C). Let Haout0 : 0 <= ic_avail_out c := proj1 (proj2 (ifp_r_out C)).
Let Hroom : ic_next_out c + ic_avail_out c <= ON := proj2 (proj2 (ifp_r_out C)).
Let Hbeg0 : 0 <= ir_out r - ic_avail_out c := proj1 (ifp_r_start C). Let Hbeg1 : ir_out r - ic_avail_out c <= ic_next_out c := proj2 (ifp_r_start C).
Let HON : ON < 2 ^ 32 := ifp_r_room C.
Let Hhold0 : 0 <= is_hold s := proj1 (ifp_r_hold C). Let Hhold1 : is_hold s < 2 ^ is_bits s := proj2 (ifp_r_hold C).
Let Hbits0 : 0 <= is_bits s := proj1 (ifp_r_bits C). Let Hbits1 : is_bits s < 64 := proj2 (ifp_r_bits C).
Let Hwsize0 : 0 <= is_wsize s := proj1 (proj1 (ifp_r_w C)). Let Hwsize1 : is_wsize s < 2 ^ 31 := proj2 (proj1 (ifp_r_w C)).
Let Hwhave0 : 0 <= is_whave s := proj1 (proj1 (proj2 (ifp_r_w C))). Let Hwhave1 : is_whave s < 2 ^ 31 := proj2 (proj1 (proj2 (ifp_r_w C))).
Let Hwnext0 : 0 <= is_wnext s := proj1 (proj2 (proj2 (ifp_r_w C))). Let Hwnext1 : is_wnext s < 2 ^ 31 := proj2 (proj2 (proj2 (ifp_r_w C))).
Let Hlenbits0 : 0 <= is_lenbits s := proj1 (proj1 (ifp_r_lb C)). Let Hlenbits1 : is_lenbits s <= 15 := proj2 (proj1 (ifp_r_lb C)).
Let Hdistbits0 : 0 <= is_distbits s := proj1 (proj2 (ifp_r_lb C)). Let Hdistbits1 : is_distbits s <= 15 := proj2 (proj2 (ifp_r_lb C)).
Let Hsane0 : 0 <= is_sane s := proj1 (ifp_r_sane C). Let Hsane1 : is_sane s < 2 ^ 31 := proj2 (ifp_r_sane C).
Let Hlmask0 : 0 <= x_lmask X := proj1 (ffx_lmask_range C). Let Hlmask1 : x_lmask X < 65536 := proj2 (ffx_lmask_range C).
Let Hdmask0 : 0 <= x_dmask X := proj1 (ffx_dmask_range C). Let Hdmask1 : x_dmask X < 65536 := proj2 (ffx_dmask_range C).
Let Hlast0 : 0 <= x_last X := proj1 (ffx_last_range C). Let Hlast1 : x_last X <= IN + 2 ^ 32 := proj2 (ffx_last_range C).
Let Hend0 : 0 <= x_end X := proj1 (ffx_end_range C). Let Hend1 : x_end X <= ON + 2 ^ 32 := proj2 (ffx_end_range C).
Let Hxbeg0 : 0 <= x_beg X := proj1 (ffx_beg_range C). Let Hxbeg1 : x_beg X <= ic_next_out c := proj2 (ffx_beg_range C).
Let HLC0 : 0 <= LC := proj1 (lc_bounds C). Let HLCN0 : 0 <= LCN := proj1 (proj2 (lc_bounds C)). Let HLC1 : LC + 4 * LCN < 2 ^ 63 := proj2 (proj2 (lc_bounds C)).
Let HDC0 : 0 <= DC := proj1 (dc_bounds C). Let HDCN0 : 0 <= DCN := proj1 (proj2 (dc_bounds C)). Let HDC1 : DC + 4 * DCN < 2 ^ 63 := proj2 (proj2 (dc_bounds C)).
Let Hhold64 : is_hold s < 2 ^ 64 := hold_lt64 C.
Let Hpow_lb0 : 1 <= 2 ^ is_lenbits s := proj1 (lenbits_pow C). Let Hpow_lb1 : 2 ^ is_lenbits s <= 32768 := proj2 (lenbits_pow C).
Let Hpow_db0 : 1 <= 2 ^ is_distbits s := proj1 (distbits_pow C). Let Hpow_db1 : 2 ^ is_distbits s <= 32768 := proj2 (distbits_pow C).
Let Hlmask_eq : x_lmask X = 2 ^ is_lenbits s - 1 := ffx_lmask_eq C. Let Hdmask_eq : x_dmask X = 2 ^ is_distbits s - 1 := ffx_dmask_eq C.
Let Hbeg_eq : x_beg X = ic_next_out c - (ir_out r - ic_avail_out c) := ffx_beg_eq C.
Let HalZ : ZP mod 8 = 0 := proj1 (ifp_align C). Let HalS : S mod 8 = 0 := proj2 (ifp_align C).
Let HI17 : 0 < I0 := proj1 (ifp_hi C).
Let HWpos : 0 < WN -> 0 < WB := proj2 (ifp_hi C).
Let Hrng_f := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.fr_f _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.fr_Z _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_S := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.fr_S _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_I := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.fr_I _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_P := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.fr_P _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_W := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.fr_W _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_L := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.fr_L _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_D := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.fr_D _ _ _ _ _ _ _ _ _ _ _ _ _ A.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : getr ?rs ?i = zw _ |- getr ?rs ?i = zw _ => rewrite H; f_equal; lia end ]
  end.
Local Ltac mlia := Z.to_euclidean_division_equations; lia.
Local Ltac brc :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
  rewrite ?Z.mod_small by lia; lia.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac clear_layout :=
  clear Hzin Hzain Hzout Hzaout Hzst Hsc Hcodes Hcodes_b Hwin Hwin_b Hinp Hinp_b Hout Hout_b Hrod
        Hd_spZ Hd_spS Hd_spI Hd_spP Hd_spW Hd_PZ Hd_PS Hd_PI Hd_PW Hd_ZS Hd_ZI Hd_ZW Hd_SI Hd_SW
        Hmap_sp Hmap_P Hmap_Z Hmap_S.
Local Ltac guards :=
  lazymatch goal with
  | |- @ex _ _ => idtac
  | |- _ => first [brc | mlia | progress (rewrite ?Z.lxor_m1_r; unfold Z.lnot); mlia | idtac]
  end.
Local Ltac kra_destr HK :=
  destruct HK as (K2 & K9 & K12 & K19 & K27 & K26 & K25 & K24 & K20 & K5 & K31 & K7 & K28 & K29 & K30 & K8 & K18).
(* the shadow facts on the memory m of a block (IfShA.memi_shf) *)
Local Ltac shf SV m ob HM :=
  destruct (memi_shf _ _ _ _ _ _ _ _ _ _ _ _ _ SV m ob A HM) as (ShZ & ShS & ShI & ShP & ShW & ShL & ShD).

(* a code-table entry byte's shadow read (IfShA.ctab_sh0_rd), at whichever of the entry's 4 bytes the goal names *)
Local Ltac ct0fin := first [ assumption | exact (ifp_r_lencode C) | exact (ifp_r_distcode C) | lia ].
Local Ltac ct0 cp i :=
  first [ solve [eapply (ctab_sh0_rd s6a_segs _ LFIX6a DFIX6a S cp i 0); ct0fin]
        | solve [eapply (ctab_sh0_rd s6a_segs _ LFIX6a DFIX6a S cp i 1); ct0fin]
        | solve [eapply (ctab_sh0_rd s6a_segs _ LFIX6a DFIX6a S cp i 2); ct0fin]
        | solve [eapply (ctab_sh0_rd s6a_segs _ LFIX6a DFIX6a S cp i 3); ct0fin] ].

Local Notation KRa := (@KREGSa sp ZP S I0 P0 X (is_lenbits s) LC DC).
Local Notation MEMIa := (@MEMINV s6a_segs mem sp (arr_len (ic_outbuf c)) ZP S P0).
Local Notation SV0 regs0 := (SAVEDa S P0 WB ZP regs0 X).
Local Notation FBa := (FBa (s:=s) (c:=c) (r:=r)).
Local Notation CINVa := (CINVa (mem:=mem) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB)).
Local Notation BINVa := (BINVa (mem:=mem) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB)).
Local Notation SIMRESa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.Iff12.SIMRESa (mem:=mem) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (RNG:=RNG)).
Hypothesis HSB : shbase_ok s6a_segs mem.

Definition xmemA (m0 : word -> option byte) (mm : option (Z * option Z)) : word -> option byte :=
  match mm with None => m0 | Some (md, mg) => brk_memA m0 ZP S md mg end.
Definition mm_ok (mm : option (Z * option Z)) : Prop := match mm with Some (_, mg) => mg_ok mg | None => True end.

Definition XINVa (regs0 R : bvmap 5 word) (m' : word -> option byte) (f' : ffs) (mm : option (Z * option Z)) : Prop :=
  KRa R /\ getr R 14 = zw (I0 + f_in f') /\ getr R 17 = zw (P0 + f_out f') /\ getr R 22 = zw (f_hold f') /\ getr R 23 = zw (f_bits f') /\
  getr R 3 = getr regs0 3 /\ getr R 4 = getr regs0 4 /\ FBa f' /\ mm_ok mm /\
  exists m0, MEMIa (SV0 regs0) m0 (f_ob f') /\ m' = xmemA m0 mm.

Lemma CINVa_XINVa : forall regs0 R m' f', CINVa regs0 R m' f' -> XINVa regs0 R m' f' None.
Proof.
  intros regs0 R m' f' (HK & HM & Hg3 & Hg4 & H14 & H17 & H22 & H23 & HFB).
  unfold XINVa. repeat (split; [assumption|]). split; [exact I|]. exists m'. split; [exact HM | reflexivity].
Qed.
Lemma BINVa_XINVa : forall regs0 R m' f' md mg, BINVa regs0 R m' f' md mg -> XINVa regs0 R m' f' (Some (md, mg)).
Proof. intros regs0 R m' f' md mg H. unfold Iff12.BINVa in H. unfold XINVa, mm_ok. cbn [xmemA]. exact H. Qed.

Definition LRESa (regs0 regs : bvmap 5 word) (m : word -> option byte) (res : ffs * option (Z * option Z)) : Prop :=
  exit_ok (fst res) = true /\
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x258)) : word) m s6a_rom)
                               (mkst R ((waddr! (AddrA.f_inflate_fast + 0xd9c)) : word) m' s6a_rom)
               /\ XINVa regs0 R m' (fst res) (snd res).

Let mstep : ffs -> ffs + (ffs * option (Z * option Z)) :=
  fun f => match fast_trip X s f with
           | FCont f' => if (f_in f' <? x_last X) && (f_out f' <? x_end X) then inl f' else inr (f', None)
           | FBreak f' mode msg => inr (f', Some (mode, msg))
           end.
Let okstep : ffs -> ffs + bool :=
  fun f => if trip_ok X s IN ON WN f then
             match fast_trip X s f with
             | FCont f' => if (f_in f' <? x_last X) && (f_out f' <? x_end X) then inl f' else inr (exit_ok f')
             | FBreak f' _ _ => inr (exit_ok f')
             end
           else inr false.

Lemma loop_simA : forall n regs0 regs m f,
  CINVa regs0 regs m f ->
  match iterK_nat n okstep f with inl _ => false | inr b => b end = true ->
  LRESa regs0 regs m (match iterK_nat n mstep f with inl f' => (f', None) | inr r => r end).
Proof.
  induction n as [|n IH]; intros regs0 regs m f HC Hok; cbn [iterK_nat] in Hok |- *; [discriminate Hok|].
  unfold okstep in Hok. unfold mstep. fold mstep. fold okstep in Hok.
  destruct (trip_ok X s IN ON WN f) eqn:Ht; [|discriminate Hok].
  pose proof (trip_simA C A regs0 regs m f HC Ht) as HT.
  destruct (fast_trip X s f) as [f'|f' md mg].
  - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.Iff12.SIMRESa] in HT. destruct HT as (R1 & m1 & Hms1 & HC1).
    pose proof HC1 as HCc. destruct HCc as (HK1 & HM1 & Hg3 & Hg4 & A14 & A17 & A22 & A23 & Bh & Bb & Bi & Bo).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.Iff2.blk_LATCHa C m1 (f_in f') (f_out f') R1 HK1 A14 A17 ltac:(lia) ltac:(lia)) as (R2 & Hms2 & HK2 & Hfr2).
    assert (HC2 : CINVa regs0 R2 m1 f').
    { unfold Iff12.CINVa. split; [exact HK2|]. split; [exact HM1|].
      split; [rewrite (Hfr2 3%bv); exact Hg3|]. split; [rewrite (Hfr2 4%bv); exact Hg4|].
      split; [rewrite (Hfr2 14%bv); exact A14|]. split; [rewrite (Hfr2 17%bv); exact A17|].
      split; [rewrite (Hfr2 22%bv); exact A22|]. split; [rewrite (Hfr2 23%bv); exact A23|].
      unfold Iff12.FBa. lia. }
    destruct ((f_in f' <? x_last X) && (f_out f' <? x_end X)).
    + specialize (IH regs0 R2 m1 f' HC2 Hok). revert IH.
      destruct (iterK_nat n mstep f') as [f''|[f'' mm]]; intros [Hx (R3 & m3 & Hms3 & HX3)];
        (split; [exact Hx|]); exists R3, m3; (split; [|exact HX3]);
        (eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms3]).
    + split; [exact Hok|]. exists R2, m1. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      apply CINVa_XINVa. exact HC2.
  - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.Iff12.SIMRESa] in HT. destruct HT as (R1 & m1 & Hms1 & HB1).
    split; [exact Hok|]. exists R1, m1. split; [exact Hms1|]. apply BINVa_XINVa. exact HB1.
Qed.

Lemma ff_loop_simA : forall regs0 regs m,
  CINVa regs0 regs m (ff0_of s c) -> ff_ok s c r = true -> LRESa regs0 regs m (If6_run.ff_loop s c r).
Proof.
  intros regs0 regs m HC Hok. unfold If6_run.ff_loop. rewrite iterZ_nat.
  unfold ff_ok, loop_ok in Hok. rewrite iterZ_nat in Hok.
  exact (loop_simA _ regs0 regs m (ff0_of s c) HC Hok).
Qed.

(** the exit memory before the exit's stores: the break's msg / mode stores keep the frame, the mapped blocks and the
    shadow of the z_stream and the state *)
(*      (           ): xmem_savedA's frame-separation goals by sep_solve after one context cut (Z arithmetic, \/ and
   sep facts only), the plain sep_solve as the fallback *)
Local Ltac sep_isZ T :=
  lazymatch T with
  | ?A /\ ?B => sep_isZ A; sep_isZ B
  | ?A \/ ?B => sep_isZ A; sep_isZ B
  | @eq Z _ _ => idtac | ~ (@eq Z _ _) => idtac | Z.le _ _ => idtac | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac | Z.gt _ _ => idtac | sep _ _ _ _ => idtac
  end.
Local Ltac sep_keep :=
  repeat match goal with
         | H : ?T |- _ => lazymatch type of T with Prop => idtac end; tryif sep_isZ T then fail else clear H
         end.
Local Ltac sep_sub :=
  match goal with
  | H : sep ?a ?n ?b _ |- sep ?a ?n (?b + _) _ => clear - H; unfold sep in *; lia
  | H : sep ?a ?n ?b _ |- sep ?a ?n ?b _ => clear - H; unfold sep in *; lia
  end.
Lemma xmem_savedA : forall regs0 m0 ob mm, MEMIa (SV0 regs0) m0 ob -> fcells s6a_segs sp (xmemA m0 mm) (SV0 regs0).
Proof.
  intros regs0 m0 ob mm HM. pose proof (MEMI_saved _ m0 ob HM) as HS.
  pose proof (fun e He => SAVEDa_ok S P0 WB ZP regs0 X e He) as Hin.
  destruct mm as [[md [a|]]|]; cbn [xmemA brk_memA]; [| | exact HS].
  - apply (fcells_store_far s6a_segs sp 240); rewrite ?length_Z_to_le_bytes; try (cbn; lia).
    3: exact Hin.
    2: first [ solve [ sep_sub ] | solve [ sep_keep; sep_solve ] | sep_solve ].
    apply (fcells_store_far s6a_segs sp 240); rewrite ?length_Z_to_le_bytes; try (cbn; lia).
    3: exact Hin.
    2: first [ solve [ sep_sub ] | solve [ sep_keep; sep_solve ] | sep_solve ].
    1: exact HS.
  - apply (fcells_store_far s6a_segs sp 240); rewrite ?length_Z_to_le_bytes; try (cbn; lia).
    3: exact Hin.
    2: first [ solve [ sep_sub ] | solve [ sep_keep; sep_solve ] | sep_solve ].
    1: exact HS.
Qed.

Lemma xmem_mappedA : forall regs0 m0 ob mm, MEMIa (SV0 regs0) m0 ob ->
  mapped (xmemA m0 mm) sp 240 /\ mapped (xmemA m0 mm) ZP 112 /\ mapped (xmemA m0 mm) S 7176.
Proof.
  intros regs0 m0 ob mm HM. pose proof (MEMI_FINV _ m0 ob HM) as HF.
  pose proof (FINV_map_sp _ m0 HF) as M1. pose proof (FINV_map_Z _ m0 HF) as M2. pose proof (FINV_map_S _ m0 HF) as M3.
  destruct mm as [[md [a|]]|]; cbn [xmemA brk_memA]; [| | split; [exact M1 | split; [exact M2 | exact M3]]];
    (split; [|split]); repeat apply mapped_wbytes; assumption.
Qed.

Lemma xmem_shzA : forall regs0 m0 ob mm, MEMIa (SV0 regs0) m0 ob ->
  shz0 s6a_segs (xmemA m0 mm) ZP 112 /\ shz0 s6a_segs (xmemA m0 mm) S 7176.
Proof.
  intros regs0 m0 ob mm HM.
  destruct (memi_shf _ _ _ _ _ _ _ _ _ _ _ _ _ (SV0 regs0) m0 ob A HM) as (ShZ & ShS & _).
  assert (Hag : agree_out [(ZP + 48, 8); (S + 8, 4)] m0 (xmemA m0 mm)).
  { destruct mm as [[md [a|]]|]; cbn [xmemA brk_memA].
    - apply agree_out_wbytes; [apply agree_out_wbytes; [apply agree_out_refl | | |] | | |];
        rewrite ?length_Z_to_le_bytes; try (cbn; lia); unfold sub_franges; cbn [in_franges]; intros; lia.
    - apply agree_out_wbytes; [apply agree_out_refl | | |];
        rewrite ?length_Z_to_le_bytes; try (cbn; lia); unfold sub_franges; cbn [in_franges]; intros; lia.
    - apply agree_out_refl. }
  split.
  - eapply (shz0_agree s6a_segs); [exact Hag | | exact ShZ]. intros y Hy. cbn [in_franges].
    pose proof (shadow_rng_out ZP 112 ZP 112 y Hrng_Z Hrng_Z ltac:(lia) Hy).
    pose proof (shadow_rng_out ZP 112 S 7176 y Hrng_Z Hrng_S ltac:(lia) Hy). lia.
  - eapply (shz0_agree s6a_segs); [exact Hag | | exact ShS]. intros y Hy. cbn [in_franges].
    pose proof (shadow_rng_out S 7176 ZP 112 y Hrng_S Hrng_Z ltac:(lia) Hy).
    pose proof (shadow_rng_out S 7176 S 7176 y Hrng_S Hrng_S ltac:(lia) Hy). lia.
Qed.

Theorem inflate_fast_runA : forall regs,
  getr regs 1 = ra -> getr regs 2 = zw (sp + 240) -> getr regs 10 = zw ZP -> getr regs 11 = zw (ir_out r) -> 0 <= ir_out r < 2 ^ 32 ->
  ff_ok s c r = true ->
  let '(f, mm) := If6_run.ff_loop s c r in
  exists R m0,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f_inflate_fast) : word) mem s6a_rom)
                   (mkst R ra (If6_6.exit_mem6 (xmemA m0 mm) ZP S I0 P0 (x_last X) (x_end X) (f_in f) (f_out f) (f_hold f) (f_bits f)) s6a_rom)
    /\ getr R 2 = zw (sp + 240)
    /\ (forall k : reg, In k [8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv -> getr R k = getr regs k)
    /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4
    /\ MEMIa (SV0 regs) m0 (f_ob f) /\ FBa f /\ f_bits f / 8 <= f_in f /\ mm_ok mm.
Proof.
  intros regs H1 H2 H10 H11 Hir Hok.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.Iff1.prologue_stepA C HSB (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.fs_Z _ _ _ _ _ _ _ _ _ _ _ _ _ A) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.fs_S _ _ _ _ _ _ _ _ _ _ _ _ _ A) Hrng_f Hrng_Z Hrng_S
              regs H10 H11 H2 Hir) as (R1 & m1 & Hms1 & HK1 & (A14 & A17 & A22 & A23) & HM1 & Ag3 & Ag4).
  assert (HC1 : CINVa regs R1 m1 (ff0_of s c)).
  { unfold Iff12.CINVa, ff0_of, Iff12.FBa. cbn [f_in f_out f_hold f_bits f_ob].
    split; [exact HK1|]. split; [exact HM1|]. split; [exact Ag3|]. split; [exact Ag4|].
    split; [exact A14|]. split; [exact A17|]. split; [exact A22|]. split; [exact A23 | lia]. }
  destruct (ff_loop_simA regs R1 m1 HC1 Hok) as [Hx (R2 & m2 & Hms2 & HX)].
  destruct (If6_run.ff_loop s c r) as [f mm]. cbn [fst snd] in Hx, HX.
  unfold exit_ok in Hx. apply Z.leb_le in Hx. rewrite Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
  destruct HX as (HK2 & B14 & B17 & B22 & B23 & Bg3 & Bg4 & HFB & Hmm & (m0 & HM0 & ->)).
  pose proof HFB as (Bh & Bb & Bi & Bo).
  assert (Hh64 : f_hold f < 2 ^ 64) by (pose proof (Z.pow_le_mono_r 2 (f_bits f) 64 ltac:(lia) ltac:(lia)); lia).
  destruct (xmem_mappedA regs m0 (f_ob f) mm HM0) as (Wsp & WZ & WS).
  destruct (xmem_shzA regs m0 (f_ob f) mm HM0) as (ShZ & ShS).
  unfold mapped in Wsp, WZ, WS.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.Iff6.blk_EXITa C A regs R2 (xmemA m0 mm) (f_in f) (f_out f) (f_hold f) (f_bits f)
              HK2 (xmem_savedA regs m0 (f_ob f) mm HM0) Wsp WZ WS ShZ ShS H1 B14 B17 B22 B23 Bb ltac:(lia) ltac:(lia) Hx ltac:(lia) ltac:(lia))
    as (R3 & Hms3 & C2 & Ckeep & C3 & C4 & _).
  exists R3, m0. split.
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2 | exact Hms3]. }
  split; [exact C2|]. split; [exact Ckeep|].
  split; [rewrite C3; exact Bg3|]. split; [rewrite C4; exact Bg4|].
  split; [exact HM0|]. split; [exact HFB|]. split; [exact Hx | exact Hmm].
Qed.

(** the FPOST pieces (U's If6_run helpers on this image; brk_memA stores msgFA's copy) *)
Local Notation LF := (FFall sp P0 (arr_len (ic_outbuf c)) ZP S).
Local Ltac cwo :=
  apply cell_write_other; rewrite ?length_Z_to_le_bytes; [ | lia | cbn; lia | lia | cbn; lia | cbn; sep_solve ].
Local Ltac cso :=
  apply cells_write_other; rewrite ?length_Z_to_le_bytes; [ | cbn; lia | lia | lia | lia | cbn; lia | cbn; sep_solve ].
Local Ltac fwo :=
  apply (fields_write_other s6a_segs _ S isl_layout _ isl_SIZE); rewrite ?length_Z_to_le_bytes;
  [ | exact isl_layout_within | lia | unfold isl_SIZE; lia | lia | cbn; lia | unfold isl_SIZE; cbn; sep_solve ].
Local Ltac sfr := first [ apply sub_franges_here; cbn; lia | apply sub_franges_later; sfr ].
Local Ltac awb := apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; [ | lia | cbn; lia | cbn; sfr ].

Lemma xmem_outA : forall m0 mm g, cells s6a_segs m0 P0 1 1 ON g -> cells s6a_segs (xmemA m0 mm) P0 1 1 ON g.
Proof.
  intros m0 mm g H. destruct mm as [[md [a|]]|]; cbn [xmemA brk_memA].
  - cso. cso. exact H.
  - cso. exact H.
  - exact H.
Qed.
Lemma xmem_scalarsA : forall m0 mm, isl_scalars s6a_segs LFIX6a DFIX6a m0 S (ISP ZP WB) s ->
  isl_scalars s6a_segs LFIX6a DFIX6a (xmemA m0 mm) S (ISP ZP WB) (match mm with None => s | Some (md, _) => iset_mode s md end).
Proof.
  intros m0 mm H. destruct mm as [[md [a|]]|]; cbn [xmemA brk_memA]; [| | exact H].
  - apply isl_upd_mode; [| lia | unfold isl_SIZE; lia]. unfold isl_scalars. fwo. exact H.
  - apply isl_upd_mode; [exact H | lia | unfold isl_SIZE; lia].
Qed.
Lemma xmem_agreeA : forall m0 mm, agree_out LF mem m0 -> agree_out LF mem (xmemA m0 mm).
Proof.
  intros m0 mm H. unfold FFall in *. destruct mm as [[md [a|]]|]; cbn [xmemA brk_memA]; [awb; awb; exact H | awb; exact H | exact H].
Qed.
Lemma xmem_growsA : forall m0 mm x, m0 x <> None -> xmemA m0 mm x <> None.
Proof.
  intros m0 mm x H. destruct mm as [[md [a|]]|]; cbn [xmemA brk_memA]; repeat apply wbytes_grows; exact H.
Qed.
Lemma xmem_msg_someA : forall m0 md a, cell s6a_segs (xmemA m0 (Some (md, Some a))) (ZP + 48) 8 (msgFA a).
Proof.
  intros m0 md a. cbn [xmemA brk_memA]. cwo. apply cell_write_same; [lia | cbn; lia].
Qed.

Local Notation EXM m fin fout hold bits := (If6_6.exit_mem6 m ZP S I0 P0 (x_last X) (x_end X) fin fout hold bits).

Lemma exit_outA : forall m g fin fout hold bits, 0 <= fout <= ON -> 0 <= fin <= IN -> 0 <= bits ->
  cells s6a_segs m P0 1 1 ON g -> cells s6a_segs (EXM m fin fout hold bits) P0 1 1 ON g.
Proof.
  intros m g fin fout hold bits Hfo Hfi Hb H. unfold If6_6.exit_mem6.
  cso. cso. cso. cso. cso. cso. exact H.
Qed.
Lemma exit_scalarsA : forall m s1 fin fout hold bits, 0 <= bits ->
  isl_scalars s6a_segs LFIX6a DFIX6a m S (ISP ZP WB) s1 ->
  isl_scalars s6a_segs LFIX6a DFIX6a (EXM m fin fout hold bits) S (ISP ZP WB) (iset_bits (iset_hold s1 (hold mod 2 ^ (bits mod 8))) (bits mod 8)).
Proof.
  intros m s1 fin fout hold bits Hb H. unfold If6_6.exit_mem6.
  apply isl_upd_bits; [| lia | unfold isl_SIZE; lia]. apply isl_upd_hold; [| lia | unfold isl_SIZE; lia].
  unfold isl_scalars. fwo. fwo. fwo. fwo. exact H.
Qed.
Lemma exit_zsA : forall m fin fout hold bits, 0 <= fout <= ON -> 0 <= fin <= IN -> 0 <= bits / 8 <= fin ->
  cell s6a_segs (EXM m fin fout hold bits) (ZP + 0) 8 (I0 + (fin - bits / 8))
  /\ cell s6a_segs (EXM m fin fout hold bits) (ZP + 8) 4 (wrap32 (5 + (x_last X - (fin - bits / 8))))
  /\ cell s6a_segs (EXM m fin fout hold bits) (ZP + 24) 8 (P0 + fout)
  /\ cell s6a_segs (EXM m fin fout hold bits) (ZP + 32) 4 (wrap32 (257 + (x_end X - fout))).
Proof.
  intros m fin fout hold bits Hfo Hfi Hb. unfold If6_6.exit_mem6. rewrite Z.add_0_r.
  split.
  { cwo. cwo. cwo. cwo. cwo.
    rewrite <- (Z.add_0_r ZP) at 2; rewrite Z.add_0_r; apply cell_write_same; [lia | cbn; lia]. }
  split.
  { cwo. cwo. cwo. apply cell_write_same; [lia | cbn; lia]. }
  split.
  { cwo. cwo. cwo. cwo. apply cell_write_same; [lia | cbn; lia]. }
  cwo. cwo. apply cell_write_same; [lia | cbn; lia].
Qed.
Lemma exit_agreeA : forall m fin fout hold bits, agree_out LF mem m -> agree_out LF mem (EXM m fin fout hold bits).
Proof.
  intros m fin fout hold bits H. unfold If6_6.exit_mem6, FFall in *.
  awb. awb. awb. awb. awb. awb. exact H.
Qed.
Lemma exit_growsA : forall m fin fout hold bits x, m x <> None -> (EXM m fin fout hold bits) x <> None.
Proof. intros m fin fout hold bits x H. unfold If6_6.exit_mem6. repeat apply wbytes_grows. exact H. Qed.
Lemma exit_msgA : forall m fin fout hold bits v, cell s6a_segs m (ZP + 48) 8 v -> cell s6a_segs (EXM m fin fout hold bits) (ZP + 48) 8 v.
Proof. intros m fin fout hold bits v H. unfold If6_6.exit_mem6.
  cwo. cwo. cwo. cwo. cwo. cwo. exact H. Qed.

(* no message stored: the bytes of strm->msg are the caller's (the walk writes the frame and the output only) *)
Lemma exit_xmem_keepA : forall m0 mm fin fout hold bits,
  match mm with Some (_, Some _) => False | _ => True end -> agree_out (FF1 sp P0 ON) mem m0 ->
  forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> EXM (xmemA m0 mm) fin fout hold bits x = mem x.
Proof.
  intros m0 mm fin fout hold bits Hmm Hag x Hx.
  pose proof Hd_ZS as DZS. pose proof Hd_spZ as DspZ. pose proof Hd_PZ as DPZ. unfold sep in DZS, DspZ, DPZ.
  unfold If6_6.exit_mem6.
  rewrite !wbytes_inside by (rewrite ?length_Z_to_le_bytes; cbn; lia).
  destruct mm as [[md [a|]]|]; cbn [xmemA brk_memA];
    [destruct Hmm | rewrite wbytes_inside by (rewrite ?length_Z_to_le_bytes; cbn; lia) |];
    apply Hag; unfold FF1; cbn [in_franges]; lia.
Qed.

Theorem inflate_fast_correctA : forall regs,
  getr regs 1 = ra -> getr regs 2 = zw (sp + 240) -> getr regs 10 = zw ZP -> getr regs 11 = zw (ir_out r) -> 0 <= ir_out r < 2 ^ 32 ->
  ff_ok s c r = true ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f_inflate_fast) : word) mem s6a_rom) (mkst R ra m' s6a_rom)
    /\ getr R 2 = zw (sp + 240)
    /\ (forall k : reg, In k if_kept -> getr R k = getr regs k)
    /\ FPOST s6a_segs LFIX6a DFIX6a mem sp c r ZP S I0 P0 WB m' (inflate_fast (mkW s c r)).
Proof.
  intros regs H1 H2 H10 H11 Hir Hok.
  pose proof (inflate_fast_runA regs H1 H2 H10 H11 Hir Hok) as HR.
  rewrite If6_run.inflate_fast_eq. destruct (If6_run.ff_loop s c r) as [f mm].
  destruct HR as (R & m0 & Hms & C2 & Ckeep & Cg3 & Cg4 & HM0 & HFB & Hx & Hmm).
  exists R. eexists. split; [exact Hms|].
  split; [exact C2|].
  split.
  { intros k Hk. unfold if_kept in Hk. cbn [In] in Hk.
    destruct Hk as [<-|[<-|Hk]].
    - exact Cg3.
    - exact Cg4.
    - apply Ckeep. cbn [In]. first [ exact Hk | solve [ clear - Hk; tauto ] | tauto ]. }
  destruct HFB as (Bh & Bb & Bi & Bo).
  pose proof (Z.div_pos (f_bits f) 8 ltac:(lia) ltac:(lia)) as Hq0.
  pose proof (Z.mod_pos_bound (f_bits f) 8 ltac:(lia)) as Hm8.
  pose proof (Z.mod_pos_bound (f_hold f) (2 ^ (f_bits f mod 8)) ltac:(apply Z.pow_pos_nonneg; lia)) as Hhm.
  rewrite If6_run.ff_fin_eq by lia.
  pose proof (MEMI_out _ m0 (f_ob f) HM0) as Mout. pose proof (MEMI_len _ m0 (f_ob f) HM0) as Mlen.
  pose proof (MEMI_ob_b _ m0 (f_ob f) HM0) as Mbytes. pose proof (MEMI_scalars C _ m0 (f_ob f) HM0) as Msc.
  pose proof (MEMI_FINV _ m0 (f_ob f) HM0) as MF.
  pose proof (FINV_agree _ m0 MF) as Mag. pose proof (FINV_grows _ m0 MF) as Mgr.
  destruct (exit_zsA (xmemA m0 mm) (f_in f - 0 + 0) (f_out f) (f_hold f) (f_bits f) ltac:(lia) ltac:(lia) ltac:(lia)) as (Z0 & Z8 & Z24 & Z32).
  replace (f_in f - 0 + 0) with (f_in f) in Z0, Z8, Z24, Z32 by lia.
  unfold FPOST, If6_run.ff_post.
  assert (COMMON :
    arr_len (f_ob f) = ON /\ (forall i, 0 <= i < ON -> 0 <= arr_get (f_ob f) i < 256)
    /\ cells s6a_segs (EXM (xmemA m0 mm) (f_in f) (f_out f) (f_hold f) (f_bits f)) P0 1 1 ON (arr_get (f_ob f))
    /\ agree_out LF mem (EXM (xmemA m0 mm) (f_in f) (f_out f) (f_hold f) (f_bits f))
    /\ (forall x, mem x <> None -> (EXM (xmemA m0 mm) (f_in f) (f_out f) (f_hold f) (f_bits f)) x <> None)).
  { split; [exact Mlen|]. split; [exact Mbytes|].
    split; [apply exit_outA; [lia | lia | lia |]; apply xmem_outA; exact Mout|].
    split; [apply exit_agreeA; apply xmem_agreeA; exact (agree_out_weaken _ _ mem m0 Mag FF1_FF)|].
    intros x Hx0. apply exit_growsA, xmem_growsA, Mgr. exact Hx0. }
  destruct COMMON as (Q1 & Q2 & Q3 & Q4 & Q5).
  pose proof (exit_scalarsA (xmemA m0 mm) _ (f_in f) (f_out f) (f_hold f) (f_bits f) ltac:(lia) (xmem_scalarsA m0 mm Msc)) as Qs.
  destruct mm as [[md [a|]]|];
    cbn [w_c w_s w_r ic_input ic_total_in ic_total_out ic_adler ic_data_type ic_outbuf ic_next_in ic_avail_in ic_next_out ic_avail_out ic_msg
         icset_outbuf icset_next_in icset_next_out icset_avail_in icset_avail_out icset_msg
         f_in f_out f_hold f_bits f_ob is_hold is_bits iset_hold iset_bits iset_mode] in Qs |- *.
  all: replace (if f_in f - f_bits f / 8 <? x_last X then 5 + (x_last X - (f_in f - f_bits f / 8)) else 5 - (f_in f - f_bits f / 8 - x_last X))
         with (5 + (x_last X - (f_in f - f_bits f / 8))) by (destruct (_ <? _); lia).
  all: replace (if f_out f <? x_end X then 257 + (x_end X - f_out f) else 257 - (f_out f - x_end X))
         with (257 + (x_end X - f_out f)) by (destruct (_ <? _); lia).
  all: split; [reflexivity|]; split; [reflexivity|]; split; [repeat split; reflexivity|].
  all: split; [exact Q1|]; split; [exact Q2|]; split; [exact Q3|].
  all: split; [exact Z0|]; split; [exact Z8|]; split; [exact Z24|]; split; [exact Z32|].
  all: split; [exact Qs|].
  all: split; [| split; [exact Q4|]; split; [exact Q5|]; lia].
  - right. exists (msgFA a). split; [apply exit_msgA; apply xmem_msg_someA | apply msgFA_ok; exact Hmm].
  - left. split; [reflexivity|]. intros x Hx0. exact (exit_xmem_keepA m0 (Some (md, None)) _ _ _ _ I Mag x Hx0).
  - left. split; [reflexivity|]. intros x Hx0. exact (exit_xmem_keepA m0 None _ _ _ _ I Mag x Hx0).
Qed.
End Walk.

End FXG.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
