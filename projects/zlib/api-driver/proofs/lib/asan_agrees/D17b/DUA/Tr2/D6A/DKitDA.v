(*           (                )             WHOLE RETARGET to the r2 ASan pin (api r2         , ASan         , lps
           ) of 11-15         D17b/D6A/DKitDA.v, from           's relabel e9 text; names kept (   (c)).
   Hand changes: FRisD / FRiD state the image range and its shadow by name, as r2's DeflKitF6a.DKF (dkf_imgsh /
   dkf_open's first conjunct) does, in place of the 11-15 decimal literal pairs (the 11-15 image's shadow start and
   length; the 11-15 image's start and length). DRAFT: not built (its D6A imports are not yet placed). *)
(* reloc14 146da4a356b615afe8012f60827d6991 *)
(* unit-d            (ASan deflate() G2, for every deflate() stage walk): the kit lemmas for a walk inside deflate()'s
   336-byte frame (zlib 1.4; 1.3.1: 352) on the dsl ASan image, in D6A/DeflStgA's Section shape (FR = DEFL_FR6a, K a variable).        's
   DStA6a_1 lemmas for deflate_stored's frame, restated for deflate():
   - [FR*]: the footprint facts as a walk's accesses meet them (DeflKitF6a.DKF opened, the shadow in division form);
   - [AF_wbytes_topD], [DI_st_topD]: AF6a and DeflKit6a.DI across a store into deflate()'s own frame (DI on both
     memories: the frame is outside DI's write set);
   - [cell_wo_offD], [cell_wo_off0D]: a frame cell across a frame store at another offset;
   - [heap_keepA]: the heap across a run confined to deflate()'s write regions, the form every stage takes as a Section
     hypothesis (discharged once, from FrameHeapA.aheap_frame_a and the call's client facts). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 DeflSlow6_1_free DeflSlow6_2_free.   (*            CalleeKits6_free dropped (no name cited;              no api-driver text imports S6Adler*;                  ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DS6a DKBase6a TreesRod6a TreesApi6a TrApi6a
  DeflBlkApi6a DeflKit6a ShadowE1 ShadowSym Callee6a CalleeF6a CalleeFk6a DeflKitA6a TrSmallApiF6a DeflKitF6a DeflStgA
  DeflFinA DeflApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DKitDA () := KReplay.lz_vm "#$6lI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I!u`=Z!sD/!tn24list00C<!tlT4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DeflStgA9DEFL_FR6a!u>25Logic3and00C9!t@T2E17BitsLib2BR!u%g6Segs6a8s6a_segs!z>>Z!yqI1!warFdC56Stdlib6ZArith6BinInt1Z3mulC!zer>ds_lit_bufsize!uCrRZ!t~s9ds_window!t$s7ds_prev!s~whead!s~wstrm!}%82eq00!wBx_!y=$!t$r<ds_hash!t'%!{f;2l!sB=3sub!sC=ad!|d=6of_natC!#8p;lengthC8!uiT7CatExec6wbytes!#5WX:SymEx2Expr2zw!}Vq8dsh_roml!#8\hKBase6a;rom_local6a!ujY6MemRel5cell!vUZ8DSLayout8p!#36%K!xO;3nat!#8:-!sE71!{Xf6ZIface7arr_len!sxrget!vHb6p!#5V$!sldhead!slZZ!sl&;zsl_scalars!t_estrm!t_b9zsl_input!|:g<DeflBlkApi6a:zsl_outA6a!~=q6RZmisc!s{q3CST!uyt5rod!#33a9!s7$_o!wgi!uf-GDo!tg`6mappedC!#G@7notK!#KaB2!#30l3arr!#=Rr8cs!|#&!t#r:cs_out_!#Bru<cs_avai!}-$!#Iz?!#IUq<region_facts!#@><pow!#A<=!#87b=p_pending_buf!#5oa6zp!}'$!sla5zp_in!w2q5dsh_KK!#QH;!xIr;BR_st_fram!#E}34Znat5Nat2Z9is_nonneg!xP<>pow_po!sN'!#IW74True00!sj<:pow!sf&K!#J?:1!#Vt;:comparison!t2>7!sL%eK!#Wc@2I4!sg&9micromega:ZM!s1';!s|%!wF$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!ulB1!sr66VarMap1t03!sD@!vP7!sD,!vB75Tauto8GFormula08I!uiC7!sQ'0C!su;5eKind!#]1<uni!t\?4kind!u~8!t|35!sJF3!sJF4K!ulL!te77EnvRing5PExpr!sI8!st13Op2!tg8!sp2!#J{<!vb%!t[F4!wl<8B!uJ&!sH6!z{-CZ!sT$Checker_sou!xI?bool!#et-!sF81!t@A=!t@0C!{9<4find!uxE3!#RZqapart_ij!tg6;ZifyClasses;rew_iff_rev!#CJ2Peano2lt!siB5mkrelI!#Po?0!#9%=6inj_lt!#39?!zkJ5!#W'YFillWinMem5!vV$!v$,5Lists7ListDef3nth!yl=pro!#g/X3D6S@!#JO,_free:zr_!#B,$sK!tAA1!#I7_Acells_write_other!zkE5!sIE7!wxI!#6>F6!#a:8or!#7D7!#;A75!sOK7!#CpaA!#U0,!#Ac%!swa8zsl_SIZE!#Mx78eq_ind_r!sD86!sD%!#aR<to_na!#LHs9!#LH$p!#G][TreesRodBtrees_rod_clear_wr!#5|f:!t-'6a3R!#TFZ7RomRead<wr_ok_!#d2^!sq':!sq%reflC!#yR?;bv_unsigned!#I\qrom!sL%!#WVa@!s7$_out!v9`!st&>!st,!v<$!th`sub_franges_here!st`:in!ss'!#[}s7zrh_img!#5yE2!#5y75False!#:1[3DS68ds6!#4,$!#:ui3ZRFC=!vHe6DKitDA3FXG=!yx%!#k[$D!x=`=!#]d$!zr'!#o{UStoreOk<!tb&growsC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!#njh!$$H%5FRMSD!syp4SPL!sxq7SPLD176!#8%g!#4x%A6a6dka_hiC;!s|a7!#=n%:HIGHMEM_LO!twwfr!zv`4cell!zmV8PropExec4getrK!$4@C1!#Yd7!#ZL$1!#a#<div!#7Z`cell!#Ey-!#KY59SatDivModCZ_div!#[e%!s,&".
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** the heap across a run confined to the regions F (the shape each stage's Section takes) *)
Definition heap_keepA
    (AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop)
    (L : ABase.alayout) (RNG : footprint) (st : AsanCtrl.astate) (LB : list ABase.ablock) (F : franges) : Prop :=
  forall m m', AHEAPa L RNG st LB m -> agree_out F m m' -> (forall x, m x <> None -> m' x <> None) ->
    AHEAPa L RNG st LB m'.

(** frame cells: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_offD : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 336) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 336)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 336 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw (B + c1)) bs) (B + c2) w2 v.
Proof.
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0D : forall M (B c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 336) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 336)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 336 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offD; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Lemma cell_write_same_eqD : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof. intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

Lemma wbytes_localD : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof.
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* the state's gzhead (S + 56) and gzindex (S + 64) cells: dsl_layout fields 7 and 8 (DS6a names no lemma for them) *)
Lemma ds6a_gzheadD : forall m S p X, ds6a_scalars m S p X -> cell s6a_segs m (S + 56) 8 (ds_gzhead X).
Proof. intros m S p X H. exact (fields_nth s6a_segs m S _ _ 7 56 8%nat _ H eq_refl eq_refl). Qed.
Lemma ds6a_gzindexD : forall m S p X, ds6a_scalars m S p X -> cell s6a_segs m (S + 64) 8 (ds_gzindex X).
Proof. intros m S p X H. exact (fields_nth s6a_segs m S _ _ 8 64 8%nat _ H eq_refl eq_refl). Qed.

(* a range ending on a granule boundary: shz (last byte r) is shz0 *)
Lemma shz_shz0D : forall segs m P len, (P + len) mod 8 = 0 -> 0 <= P -> 0 < len -> shz segs m P len -> shz0 segs m P len.
Proof.
  intros segs m P len H8 HP Hl (r & Hr & Hu). unfold shz0. unfold shz_bytes in Hu.
  destruct Hr as [->|(Hr1 & Hr2)].
  - pose proof (nshz_pos P len HP Hl) as Hn.
    replace (nshz P len) with (Datatypes.S (Nat.pred (nshz P len))) by lia.
    rewrite <- repeat_cons in Hu. cbn [repeat]. exact Hu.
  - exfalso. assert ((P + len - 1) mod 8 = 7) by (Z.div_mod_to_equations; lia). lia.
Qed.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation strm := (p_strm p).
Local Abbreviation FR := DEFL_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts *)
Lemma FRfD : rng RNG (sp - K) K.
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRisD : rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo).
Proof. exact (dkf_imgsh _ _ _ _ _ _ _ HF). Qed.
Lemma FRiD : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
Proof. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRsD : rng RNG S 5968.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRpD : rng RNG PB PBL.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRzD : rng RNG strm 112.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRsdD : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRpdD : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzdD : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & Hz & _). unfold zsl_SIZE in Hz.
  exact (wsr_divK RNG strm 112 ltac:(lia) ltac:(lia) H).
Qed.

(** * AF and DI across a store into deflate()'s own frame [sp - FR, sp) *)
Lemma AF_wbytes_topD : forall (m : word -> option byte) (b : Z) bs,
  AF m -> sp - FR <= b -> b + Z.of_nat (length bs) <= sp -> AF (wbytes m (zw b) bs).
Proof.
  intros m b bs HAF Hb0 Hb1. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO in HHI.
  apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO. lia.
  - intros x [Hx|[]] Hi. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
    unfold ZRF. cbn [in_franges]. left. lia.
Qed.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.

Lemma DI_st_topD : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof.
  ltac2:(KReplay.run1z (kr_t_DKitDA ()) [] "#'u9p%1p%2p%3p%4p%5p%6p%7p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]g004=S1=g004[S1>Q1:O1g005;S1?p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006LS1@f4f3f2O<g007cS1Ag008>S1Bg009?S1Cg00:SS1D!uN5;1S1E!s4$!s++!s//!s5+!s8%!ux&FO1!s$1S1G!s,%H!s@5IQ!tF4!s~'!sT6J!sT:!s/+G!sZ3!s^%Kg00;V!vI>O6S1L!vo1g00<gS1Mg00=DS1N!sW$O1!tP$!xS$OO2S1Pf4f3O;Q!vt$>cS1Q!wcJQ1@f5f4g00@4S1Rf3!xM$ANS1S!s2&BfS1T!s2&D>S1Uf3O1O?!t9%EVS1VQ!y6$F0S1Wf3O1Q1W!ts&O3Q1AQ!sG'GJS1X!sG%X!sG-VQ1=Q1N!s?%!uU'O3O2O2O2g00HgS1Yg00ICS1Z!u-$Q1@O2S1[f3O2Q!sB%`S1\!u<$J=S1]g00J]S1^Q1:f3O2O1O2!s_$O2Q!ztLQ1@g00K=S1_f8g00L?S1`f5O1f4O3Q1_f7Q!s6,f6O<!|J%!s+%f0Q1BQ1CQ1IQ1JQ1KQ!xE3Q1Pf6f5!wy$Q!wtP8f7Q1Rf6O1Q1S!s,%T!s,%Uf6!w`&!vt'W!s?%!wV6Q1X!sB%!wQ76!wQ7!twT9f8Q1Rf7!tw%!s,$T!s,%Uf7!tw47!tw>7!tw;7!tw5Q1YQ1[f7!s0&\f8Q1]Q!xz%7!xz]Q1_f<Q1`f9O1f8!xp%;!s6-f:!xp5!vKO;f:Q1Rf9!vK%!s,$T!s,%Uf9!vK4:!vK>:!vK;:!vK<:!vK+;!vK,:!vK0g00MC!uFC5flushp,2ra!uS/p,2HHO<g00NZ!si%O1f4!v>Q@f?Q1Rf>!v>%!s,$T!s,%Uf>!#4>+P3S1aQ1Cf@g00Q6S1bp,1pO!#6,$!#4r$R>S1cg00R]S1d!s8$S<S1e!vC$Rf?O1!uc$TNS1f!s:/O7!w+$!t'+U`S1g!t'-2!#9o'hQ1c!s%$d!s6%iQ!t+&S!sp%Q!t#&S!t#9VfS1j!t#'hQ!se,T!se1T!se-g00WlS1k!sj'Y7S1l!sj%!vn&1SQ1U!sX$6!sV%Z=S1m!sV$!sH$!sD'4!sD%[FS1n!sA23!sA%\bS1o!x$NAf@!sh'<g00^7S!sQ$ds!vy&!v#&!uG&!sQ'5!#3{$!#4%&!}`RBQ1`f?O1f>!}`%A!s6-f@O<f0!w7&BQ!y83!x$'!w<'RfA!w</!s5&!w{/CQ!xw,!wv/SfB!x]1B!s`6!xX:!s`0T!s`0k!s`&!xN7B!xN&Q!xI%C!x-+B!xI&Q1n!s<2!#3C$!x?ODfC!sc'<Q!x:-B!x:%!s,$!u%$!sL'!x:2!ut'D!vV<C!vV1C!vV3D!vV<!s`0T!s`0k!s`&!vV7C!vV1D!v@+C!vV-!s<1!vVUEfD!sc'!vV0C!vV%!s,$!u%$!sL'5!{h^FQ1`fCO1fB!{h%E!s6-fD!{h-F!wL<E!wL1E!wL3G!wL<F!wL1F!wL3G!wL9F!wL1G!w6+F!wL-!s<1!wLUHfG!sc'!wL0F!wL%!s,$!u%$!sL'5!zz7H!ur<G!ur1G!ur3H!ur9G!ur1H!u\+G!ur-!s<1!urUIfH!sc'!ur0G!ur%!s,$!u%$!sL'5!z>\JQ1`fGO1fF!z>%I!s6-fH!z>-J!vh<I!vh1I!vh3K!vh9J!vh1K!vR+J!vh-!s<1!vhULfK!sc'!vh0J!vh%!s,$T!s,%!sL%5!yZ0!u6$L!u69K!u61L!tx+K!u6-!s<1!u6UMfL!sc'!u60K!u6%!s,$T!s,%!sL%5!xvZNQ1`fKO1fJ!xv%M!s6-fL!xv%!v+$N!v+9M!v+1O!un+N!v+-!s<1!v+UPfO!sc'!v+0N!v+%!s,$T!s,%!sL%5!x:-!tf$P!tP+O!tf-!s<1!tfUQfP!sc'!tf0O!tf%!s,$T!s,%!sL%5!wjXRQ1`fOO1fN!wj%Q!s6-fP!wj%!u\$R!uF+Q!u\-S!s<+R!u\XTfS!sc'!u\0R!u\%!s,$T!s,%!sL%5!wB+nfT!tK+S!tKXUfT!sc'!tK0S!tK%!s,$T!s,%!sL%5!w#VVQ1`fSO1fR!w#%U!s6-fT!w#%nfV!uA+U!uAXXfWQ1UfV!uA3V!uA%!s,$T!s,%!sL%5!vd&!t3OYfXQ1UfW!t33W!t3%!s,$T!s,%!sL%5!vLTZQ1`fWO1fV!vL%Y!s6-fX!vL%!u%O[fZQ1UfY!u%%Ag00_IS1qf[O1Q1A!so%!s3&g00``S1rg00agS1s!t{CUfZO1O8f\f[O!#M5%c9S1tf[Q!#]B%p,1KO2S1u!s/$3Q19g00d=S1vQ1VQ1;!u8%f0O1g00dVS1wQ!#eb$xO3O1S1yQ!sP'f]f1O1Q!s?%!#Vc$i201xpB1120!#4?&!wX,!uH$S!s,%T!s,%Uf[!wXX^Q1`f[O1fZ!wX%]!s6-f\!#XG&f0Q1qf]!vt/^!s3$Q1rQ!vjG]!vj$_f^!{c&tf^Q!vW-Q!v'/`!v'4!u~1!tP'_!tPP^!tP$`f_!tP+_!tP<a!tP>!wN/!tP$S!s,%T!s,%Uf_!wNXbQ1`f_O1!v@%_fa!s6-f`!wN,!ur&a!urPa!ur$cfb!ur+b!ur<d!ur@!tALb!tA$dfc!tA+c!tA<e!tA<!w3/c!w3%!s,$T!s,%Ufc!w3XfQ1`fcO1!v/%_fe!s6-fd!{[/!ucId!uc$ffe!uc+f!uc<h!uc>!sa$g!sa<i!sa:!vD/g!vD%!s,$T!s,%Ufg!vDXjQ1`fgO1ff!vD%i!s6-fh!vD/tfi!u'<l!u'Fj!u'%!s,$T!s,%UfjO1O5f!sN0k!sN%!s,$T!s,%Ufk!uS%!#dU'!#Zz&l!#K&$MQ1h!#e#,2S1z!wl&!sU/S!sU'!#eP7!#K}&!sJ&X!sJ2g00e8S1{g00fFS1|Q1U!sQ$1Q!s2$!sT'1S1}!s}0\!#eh&=g00g_S1~!s`+O2O1S20g00i:S21!s>+S2!}=$!s`,Q!s[$!t1+O2S23O1S24Q!s\$!tJ,25O2S26!tO&Yg00jWS27Q!sw%YQ24Q!#6a&!#J-YoQ1`flO1fk!yF%n!s6-fm!#=s$!wi1n!vn%!wW9o!wWFo!wW9Q1{!wA%!sG$1Q!w><!v\%!sL%!w9%8!vV%!s9%S29O2Q!vS,Q27Q!s9$!vN&8!vN1!u94p!u9Fp!u9Cp!u9Hp!u9,:!u9&!s9$S2;!u95;!u9,:!x_^sQ1`fpO1fo!x_%r!s6-fq!x_5Sfr!v/Fs!v/Cs!v/Hs!v/,<!v/&!{o&=!v/5=!v/,<!x@>Tft!tkCt!tkHt!tk,>!tk&!s9$S2?!tk5?!tk,>!wr\wQ1`ftO1fs!wr%v!s6-fu!wr5Tfv!uaCw!uaHw!ua,@!ua&!s9$S2A!ua5A!ua,@!wL3!tE'x!tEHx!tE,B!tE&!s9$S2C!tE5C!tE,B!v~Z{Q1`fxO1fw!v~%z!s6-fy!v~+!u;'z!u;H{!u;,D!u;&!s9$S2E!u;5E!u;,D!z~4!t%4|!t%,F!t%&!s9$S2G!t%5G!t%,F!v<Wp+01@Q1`f|O1f{!v?%~!s6-f}!z?/!tz4~!tz'!tw&!s6&!tt31Q1U!t8$!sE&!u$%!#;o1!sF,!s&$2!sf6A!sfBA!sf,!v#WDQ1`!sm&!t\%3!s?&C!s?4p+01B!v9%!tq1C!tqBD!tq,g00k5!tsC!#}t@!vB$AQ1Yp,1K!sF$O2S2H!s7$2spg00lPS2IQ1hQ1D!$6x0!$6r'2JO1S2K!s2%LO1S2MO2S2NO2S2OO2S2P!t4+Q27p,1S!uU%1\p,1S!$6S3!$8A4E!#}>,2QO1S2R!u{$!s$32Q2NO2O2S2S!t@%g00lmS2TQ27!#y$'O2S2U!tM%!#y<,zO2S2V!sf$S2WO2S2X!u'/!#p|'O2S2Y!sd'g!sd0Z!sd&[O2S2\!sd1j!sd,]!sd'!#j^'!#FE$!#73'2S2^O2S2_!sv&`O2S2a!sv/g00mIS2!uG+!sx&!s7'Q1PO2S2c!v++d!t[1l!t[,e!t['!s:&!wS32J!v},S2f!w$&S2gO2S2h!tb2nVS2i!z9$!t'%j!tf'!s;'Q26O2S2k!sk&lO2S2m!sh/o\S2n!sh-oQ2T!sh$!s;'!#:a&}O2S2p!t]+qO2S2rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2y!~s%2PQ2y!~>WI!}}&F!}}%E!~>+H!s?4p+01G!~>$!t<&AQ2SQ2x!tEWM!t+&J!t+%I!tE+L!s?4p+01K!tE%!t<%AQ2XQ2w!tEWQ!t+&N!t+%M!tE+P!s?4p+01O!tE%!t<%AQ2\Q2v!tEWU!t+&R!t+%Q!tE+T!s?4p+01S!tE%!t<%AQ2aQ2u!tEWY!t+&V!t+%U!tE+X!s?4p+01W!tE%!t<%AQ2dQ2t!tEW]!t+&Z!t+%Y!tE+\!s?4p+01[!tE%!t<%AQ2hQ2s!tEWa!t+&^!t+%]!tE+`!s?4p+01_!tE%!t<%AQ2mQ2r!tEWe!t+&b!t+%a!tE+d!s?4p+01c!tE%mQ2rg010a!#;2e!#5Y$@!#63%@p,1KO2O2g0125S2z!$CGE!u$&h!u$&f!u$%eO3S2{p+01g!$CdS!#;G6!#;-$|O1S2}!#7&-~!tM&i!tM530Q2{Q1R!tS%1Q1S!s0+T!s0+U!s0&O?S3!#bF$!#Bx$W!sH+!$?G8!sE+!$?J5!sB+!$?M0S3!vw&P!w~X2~!w~$!w2$!t0$!ue$!uc$p+01ag013jS33!#AW2g!#>J$S34O1S35!xa']Q34!s>%6Q!s[&:!v_%2S37O1S38!sQ-!s7$9O2S3:Q33Q23O1S3;!sG&24O2S3<g014OS3=Q1hQ2MO2S3>Q!#?R%hO2S3?!sU'MO2!s?&2NO2!#^h$S3@!s/'!zT+!s\$Bg0157S3Cg015SS3D!t,%f1O3pB0000i212HapB0121S3EQ3BQ3C!t9'!t-+pB1!sF$Ff1g0167S3Gg016Qg0177!t<'O2Q3?eS3HO1S3IQ3@p-0!vj$=Q1=g017XS3Jg0188S3Kg018dS3Lg019PS3M!sI%:9S3N!sW$iO2S3OQ!s?$Q!s:&!$AE%2S3P!s9'dO2S3QO3S3RO3S3Sg01:bS3T!yA$;NS3UQ3KO1O3S3VQ1>!s3$g01;nS3W!tA%<LS3XQ1=f!yz$Yf1Q!s5%3O2S3ZO4S3[g01<jS3\Q1=!sd$=HS3]g01=lS3^!s;'>WS3_g01?6S3`Q3`g01?VS3ag01@6S3bQ!sQ&Q3_Q!sG$Q!sB%ZS3c!sB7f5O6S3dg01A>S3e!se:AbS3f!u?%BMS3gQ1=Q2~O2S3hg01C0S3ig01CWS3j!vN$!#Fx%2S3kO4g01D:S3lO7S3mO7Q1wQ3`O1Q3]!t<7Q!tS9Q!tN'DZS3n!wt$!t9%!v_$oQ3hO3S3pQ3i!s?'E!tR+qO4Q3l!tH/!t1>Q!t+&oQ3kO3S3r!sy$!si'S3sO8O8g01E=!sj,aO2S3tg01E_f0f2Q!zu$FQS3ug01G1S3vO2Q1VQ!s6%Qf0f!{+$vO!w?$H!zz$27f1O3O4S3wi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!|l$5i264__x2!s4$6i274__x3!s4$7i284__p!sP%8!|F/Q1Af3!}F$~f!#Q>%YQ1Zf1!xU$!$Wd%Q1Zf!s2$f4!}h-!}n'5!s+$6!s+$7!s+$8!#P7+!yB$xp+01m!#Ns'f7p+01bO6i297__arith!uH$9i2:6__sat5!s6$:i2;!s6%4!s6$;!s<'<5cstr1!s5$<i2=!s5$0!s5$=i2>4cstr!s4$>!u4$u!#69%eQ35Q36Q38Q3:Q3;Q3<Q3>Q3AQ3EQ3FQ3IQ3@!v9,!~;&!~6'Q3[Q!}[&!{%ZH\S3y!y{0z!y{2{!zi,{O8Q3tQ3w!x|%!xp%!xg%!x_%!xW%!xO%!x>-YQ1\f0f!{g$|f!x@'\f1f2!x?%S3}!x+;f0!wg$!#Tw&:p+01lO2O1S3~!x2%+01aO!wT%9!wT%!w`/!wW%!wN%!wF%OCQ2zQ31Q32Q2z!$<>$Q2{!$LAD!#;c&!$LD+!s8+!$Cg,!sq$!$DJ8!sg4!s8,O7S40!sj1!$=v8!sj4T!sj0!#?y$k!sj'!$8j5!sU'6S4!$70+Q2{!sJ$!sF-4S4!#@O$n!sC63S4!$4v$!$,hK2~Q!#B>%!sk+<S45!#tq,!s=&!#BUA5S46O2S47O2S48O2S49O2S4:O2S4;O2g01I?S4<!#Ah^Q1dQ1ig01JVS4=g01KAS4>!s<%O2Q3?g01KYS4?g01L>S4!}V$4>Q1]Q2Tg01L]S4AQ1dQ27Q3GQ1=Q2!t|$B!x6$h!s:&1hO2S4CO<!~`H!~W2g01M?S4D!~7&!~a'!#9B?g!tX,Eg01M]S4F!s<&!tZ%G!#::&!~B:Q3?f0!|vN4Q4!v6%i!$Zy&!s%2iO1S4HO1S4IO1S4JO1S4KO1S4LO1S4MO1S4N!#D%$!#^}+4O1S4OO1S4PO2S4QQ4?Q!wH1Q4A!w/&4CQ4NQ4P!w8&!sX%R!w8YQ!w3P4GQ!v{+!tE%S!v{C4Q!v{QO@g01NDS4Tg01OKS4Ug01O!x=%=O2S4VQ1dg01PG!#;+$1S!{O'!{o-O6S4Wg01QZS4X!sa%Q27Q27O4S4YO4S4ZQ4UQ4VQ1iQ4WQ4YO4!|s$R:S4[Q1Cp!#Ma$!#69Fh!#693!s8$p!#Ka/VQ!#KW4h!#KW%4\O1S4]!#K++!s7%^O2S4_!#KZ/gO2S4`O1S4a!sT-`!sl%b!xay!|X&D!#Cq&4cQ3iQ4c!xfC1Y!vT,!sc'!xxCS4d!x{/S4eQ4]Q4_Q4aQ!uV=!#BC%!#?&3XQ1=f!u%$f!#?4Cb!#?KSQ4E!{r$o!v#+!#Is83O6S4g!#G@J4EQ3i!s{,S4h!#@&G!#E?'A!#P_$f0O2f!#mD&7!u{%i!#?q38f0Q2W!{L+fNO3!wfA!wc/!w`C=!#53&7O1S4jO2S4kQ!#RZ'4j!#RZ+IQ1h!s7$S4l!#Re'4m!s/'n!#R$%!#RP$4j!#RP+!#RJ%4o!#RJ/!sk,!#RJ%4pQ3IQ4mf4Q3HO1S4q!#R01Q!#P`+Q3W!s7$!s+%Zf2!|;'O4f!|G+O4S4r!yi[d!|}B!#F4%g01SIS4s!y'$G!#N/&4O2S4tO3S4uO3Q3ig01SlS4v!sL&11Q2L!#@U$w!yX&O7S4x!#Ov^Q3kg01TOS4yQ4u!#OMP!#HP&!u=&cQ3kO3O3S4zQ3iQ!u,,8O3S4{!{Z+|O8!#H`N!#N%=1\f0!#pW$f!#{e$!#oa%4}!#];$f!$8<%f3O2S4~O!s['!s=%!#4e$f!$ur$!ym0!#NO@2U!#^l+!#8y-2!#y7%!|~'QfrO6!}$%i2?!#N=$7!s6$?!}85i2@!sH%!sX%@!sN-!}NP!#60%!{f1JQ3KQ3L!#ZC/4HO2S50Q3SO3Q3TO2Q!#Yy+51!|?9!s+%Yf3!|E-!s2/!sU8Z!sU;S52!s5/O4!}&{h!#Wz05O1O2S53!|Q+!|ND!#95U53!tC-5O2S54!#9@A6O6!#Zy`!#Yn%54Q3hO3!#9_/!s}+4hO8!}5Wi2A4__p!#Xb$AS55!yz3!#XL,2O2S56!#vr$1Yf3!s7%7f5!#XQ'3!#Wu$58!#S\&27!}Y$59!}92!}?>!s+$AS5:f0Q2OQ3x!#Xd'p+01nf8fVp+01cO8!}9%!}%5!|k5S5;!|nB4kQ4nQ4oQ!#9l&Q!#9eFYf1Q52!{G}!y|$4OO2S5<Q3iQ!#8m,!ygazQ3iQ5<!#8eP!#8L$!#8>&!z+WS5=!ys7f!#8/&Q3}!#7p&f3!#7cMS5>f0Q2H!#Z:320O2O1p+021fYp+01e!#7`&!s+$?!yS:!#7L;S5?!y_A!uU1!s%-!#7R8KO2S5@!s:1JO2S5A!s:1IO2S5B!s:'OQ3PO3S5CO3O3S5DO3S5E!#8:%!t51!t&+50Q3QO3S5F!#8d5GO3!#8f8XQ1=f4O2S5Hf2!sA67O2S5If7!#8J-Jf5!#8J-!#92'!s:&f3!sh06O2S5K!sh/O4S5LO4S5M!|dBg01U6S5N!{eV!#@o$!#jJ,2RO2S5O!#7~&2Q4O!#9C$!w-$QQ5P!#6w1S5R!#A{P!#D:'FO2S5SO3S5TO3S5U!}@$Q!#C}+5V!#:UZ!#9u89O6!#<5F5P!uP+WO7S5X!#ESaQ4yQ5T!#3g3]!wt\qQ4tO3S5Y!t|$O!t|+Z!#<IfO!#<I+!#h9'5[!t$+!y{W4!#i00!#?<AY!yt2\!#6_$S5]!#=nRi2B4__x!s@%Bi2C4__x!sH%Ci2D4__x!sP%Di2E4__x!#7B$E!#7H$!#4n:g01UZS5^!#7E$Q1Zf5!}r%_f6O2f0!#jc'!#I-&4O2O2Q5_O2O2S5`Q1Af!#}#$~f7!s:%a!#IB%3!sX&!su$b!#IB'!t-&cf8O2S5d!#?H%9!#?H%e!sD%fQ!ta'f5!#Ir-6O2O2!%D,,7f8O2f5O2S5g!#9I3!#@#HB!s+$C!s+$D!s+$E!#9s$f0!#@3-!#Ja,!#m$%!#\d/n!#Ji06f7fnp+01ap+01bO=!#:;,!#_S<@i2F1A!s3$FQ2zQ40Q4;Q!#h4d4H!#dQ&dQ4H!#U@'!#cq%!$BO$5hO2S5i!#cn9dQ27Q4BQ4HQ5!#h$&!sX%j!#cn~!#cn'E!#cn+!tE%k!}5+!#^-95i!#gkW4HQ!#g3&5h!#e&$5l!v39!v&%5j!#f{%!#fp~!#fp+5kQ4FQ!#feD5l!#feRQ4TQ!#e]'4H!#e]+Q!#eX-!#sx<h!#sx3!#eN5R!#RmF!#j2c3iQ!#m|D1Y!u;$h!#d5D!vH/S5m!#d2]!#d$[4hQ!#c;/!#bfJS5n!#bi+!#Nv$!#bi&!#b_6S5of0Q2[!xV+fJ!#bbm!#NJG!#Gu1!$3o%g01V4S5p!s1&]!sT$!~g$qQ3PO3Q3QO3!#G$5r!wA,!#aXC!#_~cQ4yQ4t!#N:P!#D|4!#_y$5s!#NS/S5t!#_kc!#_K+f3!#_@,4~!#NOOuf0Q2Y!#_74S!#_7,!yS'Mfn!#NU`Q5;Q!#NXj!#MI+!#NB&!ye$Q5qQ5BO3Q!#N4$!yZ'5GO3S5v!yU+!#K|CQ!#IVD!#HJh!#8I&S5w!t?D!#GjC!#G2a!zd%!#G2+!#F]+x!#]MWB!#FM$!#FE$!#F=FQ5`Q!#EG+f6O3Q5dQ!#Dm05b!#Da%!#DQtS5y!#DTJS!#DT,g!#DT,j!#DTT!s-$!#DO$1Q4:!#DOfI!#DO,I!#DO+OO2S5z!#DBBIQ1O!$,D&!sX${!#DB~!#DB6!tE%|!#AKCz!#DBXI!#DB'1O!#DB%}!#DB9!v&$5{!#DB~!#DB4|!#DBI}!#DB`I!#DB9!$8P<h!$8P3!#DB5NQ!#B2HQ5nQ!#@-$`!tB+fF!#@-~!#@-5!#?8,!#^u-!#^C&2Q3Z!#z90!#giy!#\N$!#g^M!#8|,!#?2XQ!#>9$]!$Uq+!xY/!#>9&!w^'Ifj!#>9~!#>9A!#=O,!#u75XQ1=!#V2$~f4!#ci,60!#d;'5J!#cA0f1Q5L!x;E!#<29!#b2T54!#?q$!#ay/!#?F~!#?F+4!#F?2!#=brQ!#;{4X!#;{9T!#;{,j!#;{,f!#;{_2Q49!#;{fK!#;{,K!#YL/FO1S61O2S62!#<'BKQ61!#<'%!sX%3!#<'~!#<'6!tE%4!#94B62!#<'XK!#<''61!#<'$65!#<'9!v&$63!#<'~!#<'364!#<'H65!#<'`K!$?~/WF!#<,+!$Lk9h!$fp$!#;n+J!$MG$!s\DO6e!#<=Pg!st+f>!#<=O2ee!#<A_!#Xmlg!#6_I!$J|%fO2O3S66!#<2;!yH@6!#{v1!#Z#F!#Y|'f1!#jo'2fO2S67!#{j&!$Vk%!s=$!$;<2!$=w,e!wt,A!wt0!#<QT1!$~S/g01XWS68O2S69!tO$eQ5!$j&%!zH$!s7$?!s\%!s7$Q39O2S6:!sS&!#=BR!#TO'5D!#{'8AQ!#zu5O3S6;!#BcB!s6$60!#zQ4Z!#=[[!ywG!#yp-|O2S6<Q5PO3S6=!#y`4!y{G6=!#>;K!#y3P7O6S6>Q5W!#wjhkQ3qO3S6?!u'$!$,U4!t$W!vj$6<!#wg+k!#@#3!woV!vv%!sr,!sSA?!wx0!#X&$!#AAa!#Wq6!#v}-3f4O2S6@f4!#v}+67Q6@!%:I%f6!#vl%5!#3;,!s[&A!$6q,6!$hU$4O2!#XZ+4Q2f!#v,$Q1YQ5c!#ws$!#X[]!#uz2!#CE'l!#C3+!#C1,:!#4\,!#9L<!t}%69!#3z%!s3$:!%4=,O2eO>!sR$!#CU$3Q48!#CUfM!#CU,M!#CU/5O1S6BO2S6C!#CUBMQ6B!#CU&!sX$D!#CU~!#CU7!tE$E!#@^CC!#CUXM!#CU+B!#CU%F!#CU9!v&$6D!#CU~!#CU4E!#CUIF!#CU`M!#CU/Y_Q1{Q1}!s+$aQ1C!%'D%j!%'D%!#CR&O3!%:B-!$\s6f0O2S6G!#Y&$!s3%HO7i2G1!$~I$Gg01Z=!%Jd'!#Cy&1S6I!tK+!tH%!t7=6GQ6HO!#4I$Gp+01FQ1}f\O6!se,i!se>2p!#Zp&}O2S6JO7!#[T+j!s^A6Jp!%'m'f0!$_&5i!$_&%6KO1S6LQ!$^T'6K!s>%M!$_#/hO2S6NO1S6O!sQ-N!sQ%PQ!$\m0Q6LQ6MQ6OQ6P!#G;Dq!u@,f:!#G<O!t5A!#\SC!$^63!$E%+!#WQ,Q!#\FZ!#>N84!$8[Cz!|f$!#GR54|!#;VM!#;D-Af2Q2TQ3|!#G#2!$1f,2!$TZ4!#:208f0Q2oQ2p!wu-=!$ve/!#G=T!y>H5Q!$KP9of9fWp+01d!$KPN!yLYQ5=Q!$Fa;1!$Fa&2fZp+01f!#_wa!tp@!#_q8!#Hw95H!$_o1!$D89!sS%K!#I<-f6!#IH-!#IC~!#IC$!$D&+E!$D&&6RO3S6SQ6R!#IHO!$M=$6S!#IHy8O6S6T!tQBh!tQ$R!tQ5!$?5$!#`pc!#wN9!#F^-4f5O2S6U!s,%V!#Fa&3|Q6U!#Fa&7!#Fa%6!~u-!s^$f6!#F^'!%/H$f5!#F^0!#3A,5O2!sW-\f6f7O2S6W!#FscD!#Fy7!%+#-mO2O1S6Xp+01n!#4J07f8p+01bp+01cO;!}G-!#cB=i2H2Zi!s4$HQ6I!#=A$m!#?M+!%Ck&g!#?M$fO3S6Y!t@$!#>a,4e!sg$!#GZ$4Q47!#GZfL!#GZ,L!#GZ-2JO1S6ZO2S6[!#GZBLQ6Z!#GZ&!sX$\!#GZ~!#GZ7!tE$]!#DcC[!#GZXL!#GZ+Z!#GZ%^!#GZ9!v&$6\!#GZ~!#GZ4]!#GZI^!#GZ`L!#y68!%[>+!#D`24^!v>$U!$7\$ZY!&5_$1[9!#D\-Q27O4i2I1ipB012Ip!#dc/BQ4!#d<Ql!t_,!#D#Q!#yTd!#6,%!$kT?!#<0&!#;[,S6_!#;j/!#<K6!sd0~!sd1`!sd05!#<}15Q3Z!#<[H!#:P96>!#etJ!s/%!#<^$6O2Q53O3S6aO3S6bQ!$cnm!$},%!#`7$KO2S6!%%6&S6d!#^Oh6cO3Q4yQ6a!t$+e!#GZ/!#\6u1Af5!#;4%0Q6A!$uv'Q59!%T3%6AQ5c!$=S'3!#;v-4O!$um9!#[QL2jQ25Q!&,O'!#~T%1Q!%n\3!s>%!%r-$!|{+=f^fbO9!}#-!#~s~!#~s4!s%%!$ef8LO2S6fQ5E!#h]'!sM16f!#hy8!~#EIf9!}2-4!}|0!sU0XQ1=f9O2!sV0!s2-!$w5:!s^$8!s^=!#H='5~f9Q5K!#G~_!$$xB!}}%!$$bM!#G'P;O6!#iJG!~CE!}c-!$_Q&!$%8fi2J4__x8!s4$Ji2K4__x9!s4$K!~5=!s%-!#Gq08O2S6g!xL$!$_P-6WO2Q6g!#Gu&:!#Gu%9O!$v|+7O2!%|['!so%Q1\f9f:O2!~}%6W!s;%YQ5e!$A4$!#H4&6!#3<-7O2O2!sP'1\f8!za$6!#H1A!#H=T!$Ag$J!s+$K!#HO1!#3{11nO1O1!#h_1!%{f3n!#4056f7fZf^p!#i$+@!#4<,!#Ho=Q1nQ!#H@43!#H@-5Q46Q2zQ1qQ2{O!&Lt+!s4$S6!%u{$!&DZB2!%cC-8!%K0$O3S6i!sd$tQ2{!&A{'S6j!&A~1!#br9f1O4!&B;5S6kO2S6lO2S6mO2g01\Sg01]e!sb$Q2{fyg01_8p!#`_&h!#BR'eg01`C!t2&!tS$AQ1Y!t;$g01aLS6nQ18!#cc$o!#G>%oQ6:!ya$of1!#YwF!#yE>!$Ne20Q3R!$U4,!sM2!$v<-!$U[6O3S6p!#yfA6_!#Wm76`!%-d^!#6F?<Q!$m[L3qQ4F!#@$%6<Q5OO3S6q!#7%b6>Q3mO7S6r!#Ag_6qQ!%-77!#B[Wp!#yv9!w$:s!vVM3r!$YP$!vS'S6s!#x[y1AQ57Q2Tf2Q6AO2O2S6t!#xF$56O2S6uQ!#wb$!s@$v!s3$8f!s@$w!$`3%6Uf6!|e$f6Q6V!si%x!#7$]!#6h$!#X0/n!#b:%1oQ!~'%8O2!#XZ'f7f9p+01cp+01d!#xD/!#PBB2i2L2Hx!v;$L!s+$0!#R^G!#ee<mf7fUp+01b!%27O6y!tFB!#ehU1o!#eh&0fX!v:%!%,K`6zO8O5Q2zQ6hQ6mg01b6!#9L%3JQ4VQ!%RK&p+01f!tY0e!#]9${O4Q3UQ4VO1S6|O3S6}p!#8-%p+01Yfug01cPQ!s=&p!#863d^!sB'O2Q6yQ6zg01ej!t?%6{Q6|!s1+!%g$I!$7{>!}d@o!#ec1!}L?!v5$Yf0f0O2!{h%f0!yD$O1!wX-!#UGB!%iJL!uK3!#qv-!#g[D3z!uKH!#3q$!#3M&YQ3|Q3|!uV'!~@%f0!#AI&O2!u_MO7O9!#Yz$g8S6~!ys6gQ39O4Q6|O3f0O2g01h@!}=%!#b9+!%Z43p,2HL!#>,B!%>v3!s%$!#=$C!#Wi2!#<y$f!sU95!#=W$!%E2O!#mo:!#=cU!#W-%}O2S70!#=nY70!%3j+2RO1O2O3S71!#:N'g01iY!sr7O5!#MEE!#=y`71!#=yr70!sr3!wU:6sQ6T!$6viB012A!zM95^Q6tg01j=S72O2Q6uQ6vQ6w!s?$xf:!$5{`!s+$Af0Q5^!#Gq%,1Sf7!#=y$7!&F^%g01jZS7!'Me&!sQ'!%,%+!sV+2V!sH2g!sH4Z!sH2j!sH4_!sH12!t45c!sj2l!sH369!sj2!#NF'!sk,k!sI$7!&YF'!uT&3xQ!#pl%f7!#?]+6!#pjTQ!#4|3!#MW&4!#5<2,1SQ73!s>4!&IS/!sC5g!sC?!$d#&2^!sC5!&H4-!s`5!&Gn&68!s`6!&G--!#7:$!s$1f1O2eQ6~g01k^p!%jT>!sP$O:!#Bm-O8Q2zQ6iQ6lQ19Q1vQ6~!#QlJhO1O8Q6oO2O1g01ljp!#kr&!s0$k!#QP+f1fsf1f0O2O6!#D;/6ie!tN$jQ6kg01nG!sW$!w{&!&:J1fmO6!#Rb$g01oR!t;,!t60n!t6&5!u\04!#^E%45efk!s4'!#^Y&!&8h$\!s3$!&@+O30!#B7%gO<ei2M3HKF!zG$Mi2N3HIN!tL$Ni2O4HOUT!s4$O!tn%n20010!s#$12!s/&i2P1H!sK$Pi2Q5Hstrm!s5$Q!sZ+1!sZ3!sU'R3HP!#56$R!sSES3HH!#]X$S!sSET3HPV!s3$T!sSEU2HW!s2$U!sREV2HS!s2$V!sREW3Hsp!s3$W!sS?2!sS$X3Hol!sS$Xi2Y3Hao!s3$Y!w@=!t5'Z4Eout!s4$Z!sTE[3Ein!s3$[!u8E\2Lh!s2$\!sRE]2L!uc%]!sRE^2Lw!s2$^!v7E_2H!#;D$_i2`3HGR!s3$`i2a2MF!s2$a!t?Eb3HAG!s3$b!sSEc3HR!z$%c!sSEd3HR!tn%d!sSC!wcEe2Z!xe%e!sRC!s+$H!sxEf2Zs!s2$f!sREg2C!x\%g!umEh2C!x\%h!sREi2C!x\%i!x\Ej3HRL!s3$ji2k3Ha!&9l$ki2l3Ha!sy%li2m3HS!&:<$mi2n2H!y'%n!uZEo2H!#3x$o!sR'1!sR<p2b!vZ%!u`%Gi2q1X!s1$qi2r1!#5=$ri2s2m!tt%so").
Qed.

(** * The run's write set: between two DI facts whose reference memories differ only inside Fx, everything changed
    lies in the call's regions (ZRF) or in Fx (the heap's and AF's frame arguments take this) *)
Lemma agree_ZRF_DI2 : forall (Fx : franges) m1 m1' m M X Y,
  DI m1 m X -> DI m1' M Y -> agree_out Fx m1 m1' ->
  agree_out (ZRF K S sp p zp ds ++ Fx) m M.
Proof.
  intros Fx m1 m1' m M X Y (_ & HR1 & _) (_ & HR2 & _) Hag.
  pose proof HR1 as (_ & _ & _ & _ & _ & _ & (_ & _ & HAG1 & _ & _) & HC1).
  pose proof HR2 as (_ & _ & _ & _ & _ & _ & (_ & _ & HAG2 & _ & _) & HC2).
  pose proof HC1 as (_ & _ & _ & _ & Eo1 & Hao1 & _). pose proof HC2 as (_ & _ & _ & _ & Eo2 & Hao2 & _).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  assert (W1 : forall x, in_franges (GDo S p zp ds sp K FR (ds_strm X)) x -> in_franges (ZRF K S sp p zp ds ++ Fx) x).
  { intros x Hx. apply in_franges_appA. left. unfold GDo, ZRF, ds6_SIZE, zsl_SIZE, FR, DEFL_FR6a in *.
    cbn [in_franges] in Hx |- *. lia. }
  assert (W2 : forall x, in_franges (GDo S p zp ds sp K FR (ds_strm Y)) x -> in_franges (ZRF K S sp p zp ds ++ Fx) x).
  { intros x Hx. apply in_franges_appA. left. unfold GDo, ZRF, ds6_SIZE, zsl_SIZE, FR, DEFL_FR6a in *.
    cbn [in_franges] in Hx |- *. lia. }
  assert (W3 : forall x, in_franges Fx x -> in_franges (ZRF K S sp p zp ds ++ Fx) x).
  { intros x Hx. apply in_franges_appA. right. exact Hx. }
  intros x Hx.
  rewrite (HAG2 x ltac:(intro H; apply Hx; apply W2; exact H)).
  rewrite (Hag x ltac:(intro H; apply Hx; apply W3; exact H)).
  symmetry. exact (HAG1 x ltac:(intro H; apply Hx; apply W1; exact H)).
Qed.

(** * The heap from DI: every memory DI relates agrees with mem outside ZRF and keeps mem's cells (BR), so a stage
    with no fake frame gets the heap at its exit from the heap at deflate()'s entry, whatever its calls did *)
Lemma DI_heapD
    (AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop)
    (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock) :
  (forall m', agree_out (ZRF K S sp p zp ds) mem m' -> (forall x, mem x <> None -> m' x <> None) ->
     AHEAPa L RNG st LB m') ->
  forall m1 m X, DI m1 m X -> AHEAPa L RNG st LB m.
Proof.
  intros HKM m1 m X (HB & _ & _).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & Hag & _ & _ & Hg).
  exact (HKM m Hag Hg).
Qed.

(** * The frame cells (saved registers, spills, &s->gzhead) across a store outside the window under and in deflate()'s
    frame *)
Lemma frame_keepD : forall m (b : Z) bs (regs0 : bvmap 5 word),
  0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 -> (b + Z.of_nat (length bs) <= sp - K \/ sp <= b) ->
  FRMSD sp m regs0 -> SPLD S p flush sp m -> SPLD176 S sp m ->
  FRMSD sp (wbytes m (zw b) bs) regs0 /\ SPLD S p flush sp (wbytes m (zw b) bs) /\ SPLD176 S sp (wbytes m (zw b) bs).
Proof.
  ltac2:(KReplay.run1z (kr_t_DKitDA ()) [] "#1CIp%1p%2p%3p%4p%5p%6p%7p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q15!sY%;O1pB1000g004=S1<g004[S1=Q1;O1g020ZQ!tL$;1S1>!tC$!t;&?O1S1@Q1:O2g00HgS1Ag00jWS1Bf2O2Q!s5$I`S1Cf3g00J=S1Dg00J]S1EQ1;f2O2O1!sb$lPS1Fg00:SS1G!t1/HQ1GQ!u8%IO2S1JO2g01UZS1KQ1AQ1Cf4Q1DQ!sv%3!sv+ICS1Lp,2spp,1KO2S1M!t^$!s9$f4O2O2g021FS1N!s9%6f3O3g022YS1Op,1Sp,1pp,5flush!sI%7O5g023kS1P!sG%2spf8!s\$5@p,3ROMp,3mem!se,2zpp,2ds!so-ra!te+g006LS1Qp,2HAO<g007cS1R!vU$26VQ!u&/Q1FQ!v'&>!s%'!wE$SO1S1TO1S1UO1S1VO2S1WO2S1X!uY$7i!thWQ!tc/lmS1Y!s8$1KO2Q!to$Q!wl&!s%M>!s%R!sk88!y'%ZO1!s$kS1[!w-$S1\Q1X!uS$Rg029?S1]g009?S1^g00K=S1_f<g00L?S1`f;O1f:O3S1aQ1CQ!z%&!v34!u=%!wm$bO1S1c!tB'd!s,%eO2S1f!s]1!sZ%!sU$g!tu/hO2S1ig00R>S1jQ!s%7g00R]S1k!sW%lO1S1m!si/ng01aLS1oQ19g02:AS1pf9g02;BS1qQ1@!tX$3!~R$;eS1rO3S1sO2O2O5!v8$]Q1^Q!ui&f!ud4gO1S1t!t9%u!s,%vO2S1wQ1nQ!tC$Q1pf9Q!t9,5O1S1xQ!t7%y!t7I!y7+4O1S1zO1S1{!u[/|O2S1}!tA<zO1!t>&~!uOL!t-$S20O1S2!t4%22O2S23!t4<2!t7$S24!t<'25!uTK24!uD-26O2S27!t6<{!t-+8!uDK!t-19O2S2:!t-<g!t-+;!wdO5O1S2<!t6/=O2S2>!t6<c!t6+?!u>L!t-0@O2S2A!wV?SO1S2B!t6+C!uFL6!t6/DO2S2E!t6<T!t-+F!t-@ZO1S2GO2S2H!u&?!tR+!#;S$2IO1S2JO1S2KO1S2L!t:&M!|HR!sw,NO1S2OO1S2P!uZ,QO2S2R!tf<>Q!tQ%S!ub+T!wzLO!t2'U!s,%VO2S2W!uy?>Q!ul%XO1S2Y!tA+Z!tA'!ufA2Q!uY%[!x2/\O2S2]!uV?!t;$^!t;+_!t;%!s+$!s$6!#9'$!tY<2K!tE%`O1S2aO2S2b!tJ$Cg02<AS2c!s1$0Y7S2dp,1pO1Q1xO2S2e!#>20!wy&fO2S2gO2S2h!v}3!s%E!#<dB!xu,!s$QS2iO2S2j!xsA2Y!sR%kO1S2lO2S2mQ1nQ2e!yRD!x/%S2nO1S2oO1S2pO2S2q!vg%Q!vb$p,1SQ1GQ20O1O2S2rQ!vE%sQ!tk%t!t4;2UO1S2uO2S2vQ1np,1S!t_<uO1S2wO2S2x!sQ$!#As$!sU<dO1S2yO2S2z!ty/Q!xX+2LO2S2{!ty&|!ty&}!v/EB!wA,~O2S30!v%5xO2S31!t%%32!t%%33!}^ET!t%+34O2S35Q1nQ31!s_>2`!sU%6O2S37!w[71t!w[$38!t]&9!t]&:!u`ES!t],;O2S3<!t]$8!t]?!#A8$3=O2S3>!t]'!|k+GQ17O1S3?O2S3@!tOE^!tO,AO2S3B!uW,3@!uF&C!uF&D!#4B:2o!sh%EO2S3F!{]$!t_&!#3_A!zm5!sn$GO2S3!#93$!{`,n!w'%I!tS5!uc%J!tF$r!t@'f1Q!#Ft+]Q1^f?Q!sz%!si,f?Q!s],!#5@0_f@Q1`f?O1f>O3S3KQ1i!#6T/=Q!#Dl43KQ!#D?1=Q!#D%43KQ!#CJ1=Q!#C743KQ!#Bb1=Q!#BG43KQ!#Ax1=Q!#Ae43KQ!#A>1=Q!#A'43KQ!#@T1=Q!#@A43KQ!#?r1=Q!#?W43KQ!#?01=Q!#>u43KQ!#>b1=Q!#>/43KQ!#=H1=Q!#=,43KQ!#<[1=Q!#<813KQ!#;a1=Q!#;FO3KQ!#:~$!#8[03KQ!#8;63KQ!#7k$!#7D03KQ!#7173KQ!#6v;3KQ!#6c$!#6<03KQ!#5r$!#5P03KQ!#5-63KQ!#4n$!#4G03KQ!#3}63KQ!#3e$!#3L03KQ!#3&$!~l-3KQ!~TU3K!}E4!s:$!}}36!sB%fA!}t5B!}t3!s<$C!wj7fC!wi7fC!wh7fC!wg8fC!wf<fC!we7fC!wd7fC!wc7fC!wb7fC!wa7fC!w`7fC!w_4fC!w^J!sk$!w_'1_fDQ1`fCO1fBO3S3L!#5Q2A!#5Q6L!#5Q2A!#5Q6L!#5Q2A!#5Q6L!#5Q2A!#5Q6L!#5Q2A!#5Q6L!#5Q2A!#5Q6L!#5Q2A!#5Q6L!#5Q2A!#5Q6L!#5Q2A!#5Q6L!#5Q2A!#5Q6L!#5Q2A!#5Q6L!#5Q2A!#5Q3L!#5Q2A!#5QQL!#5Q8L!#5Q8L!#5Q8L!#5Q9L!#5Q=L!#5Q8L!#5Q8L!#5Q8L!#5Q8L!#5Q8L!#5Q8L!#5Q5L!#5QVL!#5Q5L!#5Q4;!sB%fE!#5$7F!#5$7F!#5$7F!#5$8F!#5$<F!#5$7F!#5$7F!#5$7F!#5$7F!#5$7F!#5$7F!#5$4F!#5$N!sX$G!vE8G!vE8G!vE9G!vE=G!vE8G!vE8G!vE8G!vE8G!vE8G!vE8G!vE5G!vEH!si$!sl&Q1_fHQ1`fGO1fFO3S3M!#8E2E!#8E6M!#8E2E!#8E6M!#8E2E!#8E6M!#8E2E!#8E6M!#8E2E!#8E6M!#8E2E!#8E6M!#8E2E!#8E6M!#8E2E!#8E6M!#8E2E!#8E6M!#8E2E!#8E6M!#8E2E!#8E6M!#8E2E!#8E3M!#8E2E!#8EQM!#8E8M!#8E8M!#8E8M!#8E9M!#8E=M!#8E8M!#8E8M!#8E8M!#8E8M!#8E8M!#8E8M!#8E5M!#8EVM!#8E5M!#8E40!sB%fI!#4h7J!#4h7J!#4h8J!#4h<J!#4h7J!#4h7J!#4h7J!#4h7J!#4h7J!#4h7J!#4h4J!#4hL!sV$!#Mz7f!#My8f!#Mx<f!#Mw7f!#Mv7f!#Mu7f!#Mt7f!#Ms7f!#Mr7f!#Mq4f!#MpF!sg$!sj&Q1_fLQ1`fKO1fJO3S3N!#7m2I!#7m6N!#7m2I!#7m6N!#7m2I!#7m6N!#7m2I!#7m6N!#7m2I!#7m6N!#7m2I!#7m6N!#7m2I!#7m6N!#7m2I!#7m6N!#7m2I!#7m6N!#7m2I!#7m6N!#7m2I!#7m6N!#7m2I!#7m3N!#7m2I!#7mQN!#7m8N!#7m8N!#7m8N!#7m9N!#7m=N!#7m8N!#7m8N!#7m8N!#7m8N!#7m8N!#7m8N!#7m5N!#7mVN!#7m5N!#7m<!#;Z7f!vj9f!vi=f!vh8f!vg8f!vf8f!ve8f!vd8f!vc8f!vb5fN!#4PJ!sT$O!um9O!um=O!um8O!um8O!um8O!um8O!um8O!um8O!um5O!umD!se$!sh&Q1_fPQ1`fOO1fNO3S3O!#7=2M!#7=6O!#7=2M!#7=6O!#7=2M!#7=6O!#7=2M!#7=6O!#7=2M!#7=6O!#7=2M!#7=6O!#7=2M!#7=6O!#7=2M!#7=6O!#7=2M!#7=6O!#7=2M!#7=6O!#7=2M!#7=6O!#7=2M!#7=3O!#7=2M!#7=QO!#7=8O!#7=8O!#7=8!|b9!s>$!#7=;!|d8Q3!|e8!s=$!#7=6!|g8!s=$!#7=6!|i8!s=$!#7=3O!#7=VO!#7=5O!#7=<Q!#488R!#48<R!#487R!#487R!#487R!#487R!#487R!#487R!#484R!#48H!sR$S!uT=S!uT8S!uT8S!uT8S!uT8S!uT8S!uT8S!uT5S!uTB!sc$!sf&Q1_fTQ1`fSO1fRO3S3P!#6d2Q!#6d6P!#6d2Q!#6d6P!#6d2Q!#6d6P!#6d2Q!#6d6P!#6d2Q!#6d6P!#6d2Q!#6d6P!#6d2Q!#6d6P!#6d2Q!#6d6P!#6d2Q!#6d6P!#6d2Q!#6d6P!#6d2Q!#6d6P!#6d2Q!#6d3P!#6d2Q!#6dQP!#6d8P!#6d8P!#6d8P!#6d9P!#6d=P!#6d8P!#6d8P!#6d8P!#6d8P!#6d8P!#6d8P!#6d5P!#6dVP!#6d5P!#6d<U!#3w<V!#3w7V!#3w7V!#3w7V!#3w7V!#3w7V!#3w7V!#3w4V!#3wF!sP$W!u78W!u78W!u78W!u78W!u78W!u78W!u75W!u7@!sa$!x<'1_fXQ1`fWO1fVO3S3Q!#6-2U!#6-6Q!#6-2U!#6-6Q!#6-2U!#6-6Q!#6-2U!#6-6Q!#6-2U!#6-6Q!#6-2U!#6-6Q!#6-2U!#6-6Q!#6-2U!#6-6Q!#6-2U!#6-6Q!#6-2U!#6-6Q!#6-2U!#6-6Q!#6-2U!#6-3Q!#6-2U!#6-QQ!#6-8Q!#6-8Q!#6-8!#B>8!s>$!#6-;Q!#6-8Q!#6-8Q!#6-8Q!#6-8Q!#6-8Q!#6-8Q!#6-5Q!#6-VQ!#6-5Q!#6-<Y!#3Z7Z!#3Z7Z!#3Z7Z!#3Z7Z!#3Z7Z!#3Z7Z!#3Z4Z!#3ZD!sN$[!tw8[!tw8[!tw8[!tw8[!tw8[!tw5[!tw>!s_$!w_'1_f\Q1`f[O1fZO3S3R!#5Q2Y!#5Q6R!#5Q2Y!#5Q6R!#5Q2Y!#5Q6R!#5Q2Y!#5Q6R!#5Q2Y!#5Q6R!#5Q2Y!#5Q6R!#5Q2Y!#5Q6R!#5Q2Y!#5Q6R!#5Q2Y!#5Q6R!#5Q2Y!#5Q6R!#5Q2Y!#5Q6R!#5Q2Y!#5Q3R!#5Q2Y!#5QQR!#5Q8R!#5Q8R!#5Q8R!#5Q9!#Pj<!sB$!#5Q6!#Pl7!s=$!#5Q6!#Pn7!s=$!#5Q6!#Pp7!s=$!#5Q3R!#5QVR!#5Q5R!#5Q<]!#3B7^!#3B7^!#3B7^!#3B7^!#3B7^!#3B4^!#3BB!sL$_!t_8_!t_8_!t_8_!t_8_!t_5_!t_<!s]$!w/'1_f`Q1`f_O1f^O3S3S!#4y2]!#4y6S!#4y2]!#4y6S!#4y2]!#4y6S!#4y2]!#4y6S!#4y2]!#4y6S!#4y2]!#4y6S!#4y2]!#4y6S!#4y2]!#4y6S!#4y2]!#4y6S!#4y2]!#4y6S!#4y2]!#4y6S!#4y2]!#4y3S!#4y2]!#4yQS!#4y8S!#4y8S!#4y8S!#4y9!#\7<!sB$!#4y6!#\97!s=$!#4y6!#\;7!s=$!#4y6!#\=7!s=$!#4y3S!#4yVS!#4y5S!#4y<a!#3&7b!#3&7b!#3&7b!#3&7b!#3&4b!#3&@!sJ$c!tG8c!tG8c!tG8c!tG5c!tG:!s[$!vW'1_fdQ1`fcO1fbO3S3T!#4I2a!#4I6T!#4I2a!#4I6T!#4I2a!#4I6T!#4I2a!#4I6T!#4I2a!#4I6T!#4I2a!#4I6T!#4I2a!#4I6T!#4I2a!#4I6T!#4I2a!#4I6T!#4I2a!#4I6T!#4I2a!#4I6T!#4I2a!#4I3T!#4I2a!#4IQT!#4I8T!#4I8T!#4I8T!#4I9T!#4I=T!#4I8T!#4I8T!#4I8T!#4I8T!#4I8T!#4I8T!#4I5T!#4IVT!#4I5T!#4I<e!~j8f!~j8f!~j8f!~j5f!~j?!sH$g!t/8g!t/8g!t/5g!t/8!sY$!v#'1_fhQ1`fgO1ffO3S3U!#3q2e!#3q6U!#3q2e!#3q6U!#3q2e!#3q6U!#3q2e!#3q6U!#3q2e!#3q6U!#3q2e!#3q6U!#3q2e!#3q6U!#3q2e!#3q6U!#3q2e!#3q6U!#3q2e!#3q6U!#3q2e!#3q6U!#3q2e!#3q3U!#3q2e!#3qQU!#3q8U!#3q8U!#3q8U!#3q9!#iT<!sB$!#3q6U!#3q8U!#3q8U!#3q8U!#3q8U!#3q8U!#3q5U!#3qVU!#3q5U!#3q<i!~R8j!~R8j!~R5j!~R=!sF$k!so8k!so5k!so6!sW$!uO'1_flQ1`fkO1fjO3S3V!#3A2i!#3A6V!#3A2i!#3A6V!#3A2i!#3A6V!#3A2i!#3A6V!#3A2i!#3A6V!#3A2i!#3A6V!#3A2i!#3A6V!#3A2i!#3A6V!#3A2i!#3A6V!#3A2i!#3A6V!#3A2i!#3A6V!#3A2i!#3A3V!#3A2i!#3AQV!#3A8V!#3A8V!#3A8V!#3A9V!#3A=!#up7Q3!#uq7!s=$!#3A6!#us7!s=$!#3A6!#uu7!s=$!#3A3V!#3AVV!#3A5V!#3A<m!~:8n!~:5n!~:;!sD$o!sW5o!sW4!xc01_fpQ1`foO1fnO3S3W!~i3m!~i7W!~i3m!~i7W!~i3m!~i7W!~i3m!~i7W!~i3m!~i7W!~i3m!~i7W!~i3m!~i7W!~i3m!~i7W!~i3m!~i7W!~i3m!~i7W!~i3m!~i7W!~i3m!~i4W!~i3m!~iRW!~i9W!~i9W!~i9W!~i:W!~i>!$#J7Q3!$#K7!s=$!~i7!$#M7!s=$!~i7!$#O7!s=$!~i4W!~iWW!~i6W!~i=q!}z5r!}z9!sB$s!}f3p!}f5fs!}e3p!}e5fs!}d3p!}d5fs!}c3p!}c5fs!}b3p!}b5fs!}a3p!}a5fs!}`3p!}`5fs!}_3p!}_5fs!}^3p!}^5fs!}]3p!}]5fs!}\3p!}\5fs!}[3p!}[2fs!}Z3p!}ZB!t'$!yl'1_ftQ1`fsO1frO3S3X!xv3q!#7^6X!xw3q!#7^6X!xx3q!#7^6X!xy3q!#7^6X!xz3q!#7^6X!x{3q!#7^6X!x|3q!#7^6X!x}3q!#7^6X!x~3q!#7^6X!y#3q!#7^6X!y$3q!#7^6X!y%3q!#7^3X!y&3q!#7^QX!#7^8X!#7^8X!#7^8X!#7^9X!#7^=X!#7^8X!#7^8X!#7^8X!#7^8X!#7^8X!#7^8X!#7^5X!#7^VX!#7^5X!#7^4l!sB%fu!}73r!#7/5v!}63s!#7/5v!}53s!#7/5v!}43s!#7/5v!}33s!#7/5v!}23s!#7/5v!}13s!#7/5v!}03s!#7/5v!}/3s!#7/5v!}-3s!#7/5v!},3s!#7/5v!}+3s!#7/2v!}'3s!#7/F!sa$w!x=3t!x=6w!x=3t!x=6w!x=3t!x=6w!x=3t!x=6w!x=3t!x=6w!x=3t!x=6w!x=3t!x=6w!x=3t!x=6w!x=3t!x=6w!x=3t!x=6w!x=3t!x=3w!x=3t!x=@!t%$!t+&Q1_fxQ1`fwO1fvO3S3Y!~33u!#<D6Y!xu3u!#<D6Y!xv3u!#<D6Y!xw3u!#<D6Y!xx3u!#<D6Y!xy3u!#<D6Y!xz3u!#<D6Y!x{3u!#<D6Y!x|3u!#<D6Y!x}3u!#<D6Y!x~3u!#<D6Y!y#3u!#<D3Y!y$3u!#<DQY!#<D8Y!#<D8Y!#<D8Y!#<D9Y!#<D=!$@l7Q3Y!#<D8Y!#<D8Y!#<D8Y!#<D8Y!#<D8Y!#<D5Y!#<DVY!#<D5Y!#L|<y!|i3v!#6`5z!|h3w!#6`5z!|g3w!#6`5z!|f3w!#6`5z!|e3w!#6`5z!|d3w!#6`5z!|c3w!#6`5z!|b3w!#6`5z!|a3w!#6`5z!|`3w!#6`5z!|_3w!#6`2z!|^3w!#6`D!s_${!wn3x!wn6{!wn3x!wn6{!wn3x!wn6{!wn3x!wn6{!wn3x!wn6{!wn3x!wn6{!wn3x!wn6{!wn3x!wn6{!wn3x!wn6{!wn3x!wn3{!wn3x!wn>!t#$!t&&Q1_f|Q1`f{O1fzO3S3Z!#;N2y!#;N6Z!}c3y!#;N6Z!xt3y!#;N6Z!xu3y!#;N6Z!xv3y!#;N6Z!xw3y!#;N6Z!xx3y!#;N6Z!xy3y!#;N6Z!xz3y!#;N6Z!x{3y!#;N6Z!x|3y!#;N6Z!x}3y!#;N3Z!x~3y!#;NQZ!#;N8Z!#;N8Z!#;N8Z!#;N9Z!#;N=Z!#;N8!$U=7!s=$!#;N6!$U?7!s=$!#;N6!$UA7!s=$!#;N3Z!#;NVZ!#;N5Z!#;N<}!|C3z!#695~!|B3{!#695~!|A3{!#695~!|@3{!#695~!|?3{!#695~!|>3{!#695~!|=3{!#695~!|<3{!#695~!|;3{!#695~!|:3{!#692~!|93{!#69B]Q1^p+01@!wJ3|!wJ5!sN&7!sN38!sN9:!sN3;!sN9>!sN3?!sN9A!sN3C!sN9E!sN3F!sN9H!sN3M!sN9R!sN3T!sN9W!sN3!wb0!sK&]!sK3!we:!t'$!t-&Q1_p+01AQ1`!sl$O1f~O3S3[!#:|2}!#:|6[!#:|2}!#:|6[!}_3}!#:|6[!y<3}!#:|6[!y:3}!#:|6[!y83}!#:|6[!y63}!#:|6[!y43}!#:|6[!y23}!#:|6[!y03}!#:|6[!y-3}!#:|6[!y+3}!#:|3[!y&3}!#:|Q[!#:|8[!#:|8[!#:|8[!#:|9[!#:|=[!#:|8!$gB7!s=$!#:|6!$gD7!s=$!#:|6!$gF7!s=$!#:|3[!#:|V[!#:|5[!#:|;p+01B!{x3~!#668C!{z2!~m&8!sQ9:!sQ6;!sQ9>!sQ6?!sQ9A!sQ6C!sQ9E!sQ6F!sQ9H!sQ6M!sQ9R!sQ6T!sQ9W!sQ6!#6N3C!|J2!sN&!#6Q>!sa'D!wV6A!wV9D!wV6A!wV9D!wV6A!wV9D!wV6A!wV9D!wV6A!wV9D!wV6A!wV9D!wV6A!wV9D!wV6A!wV6D!wV6!%sF:!t/$!t2&!#;#%E!#;#%DO1p+01CO3S3\!#;&1p!}&$!#;,5\!#;,1!sO&y!sO7}!sO6!#;34\!~92!sO%!#;65\!yb6B!#;96\!y`6B!#;<6\!y^6B!#;?6\!y\6B!#;B6\!yZ6B!#;E6\!yX6B!#;H6\!yV6B!#;K6\!yT6B!#;N3\!yR6B!#;QQ\!#;Q8\!#;Q8\!#;Q8\!#;Q9\!#;Q=\!#;Q8\!#;Q8\!#;Q8\!#;Q8\!#;Q8\!#;Q8\!#;Q5\!#;QV\!#;Q5\!#;Q?F!{m6C!#6Q8G!{o6D!#6Q8G!{q6D!#6Q8G!{s6D!#6Q8G!{u6D!#6Q8G!{w6D!#6Q8G!{y6D!#6Q8G!{{6D!#6Q5G!{}6D!#6Q>!s_'H!w%6E!w%9H!w%6E!w%9H!w%6E!w%9H!w%6E!w%9H!w%6E!w%9H!w%6E!w%9H!w%6E!w%6H!w%6!%uU8!t,$!|0'!#:R$I!#:R%H!#:R$GO3S3]!#:R5F!#:R6]!#:R5F!#:R6]!#:R5F!#:R6]!#:R5F!#:R6]!}c6F!#:R6]!y^6F!#:R6]!y\6F!#:R6]!yZ6F!#:R6]!yX6F!#:R6]!yV6F!#:R6]!yT6F!#:R6]!yR6F!#:R3]!yP6F!#:RQ]!#:R8]!#:R8]!#:R8]!#:R9]!#:R=]!#:R8!%&}7!s=$!#:R6]!#:R8]!#:R8]!#:R8]!#:R5]!#:RV]!#:R5]!#:R?J!{D6G!#5|8K!{F6H!#5|8K!{H6H!#5|8K!{J6H!#5|8K!{L6H!#5|8K!{N6H!#5|8K!{P6H!#5|5K!{R6H!#5|<!s]'L!vT6I!vT9L!vT6I!vT9L!vT6I!vT9L!vT6I!vT9L!vT6I!vT9L!vT6I!vT6L!vT6!%w:6!t'$!{-'!#9P$M!#9P%L!#9P$KO3S3^!#9P5J!#9P6^!#9P5J!#9P6^!#9P5J!#9P6^!#9P5J!#9P6^!#9P5J!#9P6^!}26J!#9P6^!yZ6J!#9P6^!yX6J!#9P6^!yV6J!#9P6^!yT6J!#9P6^!yR6J!#9P6^!yP6J!#9P3^!yN6J!#9PQ^!#9P8^!#9P8^!#9P8^!#9P9^!#9P=^!#9P8^!#9P8!%=P7!s=$!#9P6!%=R7!s=$!#9P6!%=T4!s:$!#9PT^!#9P5^!#9P?N!zs6K!#5O8O!zu6L!#5O8O!zw6L!#5O8O!zy6L!#5O8O!z{6L!#5O8O!z}6L!#5O5O!{#6L!#5O:!s['P!v#6M!v#9P!v#6M!v#9P!v#6M!v#9P!v#6M!v#9P!v#6M!v#6P!v#6!%xM4!t%$!z+'!#8N$Q!#8N%P!#8N$OO3S3_!#8N5N!#8N6_!#8N5N!#8N6_!#8N5N!#8N6_!#8N5N!#8N6_!#8N5N!#8N6_!#8N5N!#8N6_!|Y6N!#8N6_!yV6N!#8N6_!yT6N!#8N6_!yR6N!#8N6_!yP6N!#8N6_!yN6N!#8N3_!yL6N!#8NQ_!#8N8_!#8N8_!#8N8_!#8N9_!#8N=_!#8N8_!#8N8!%M?7!s=$!#8N6!%MA7!s=$!#8N6!%MC4!s:$!#8NT_!#8N5_!#8N?R!zJ6O!#4z8S!zL6P!#4z8S!zN6P!#4z8S!zP6P!#4z8S!zR6P!#4z5S!zT6P!#4z8!sY'T!uR6Q!uR9T!uR6Q!uR9T!uR6Q!uR9T!uR6Q!uR6T!uR6!%y72!t#$!y&'!#7L$U!#7L%T!#7L$SO3S3`!#7L5R!#7L6`!#7L5R!#7L6`!#7L5R!#7L6`!#7L5R!#7L6`!#7L5R!#7L6`!#7L5R!#7L6`!#7L5R!#7L6`!|$6R!#7L6`!yR6R!#7L6`!yP6R!#7L6`!yN6R!#7L6`!yL6R!#7L3`!yJ6R!#7LQ`!#7L8`!#7L8`!#7L8`!#7L9`!#7L=`!#7L8`!#7L8`!#7L8`!#7L8`!#7L8`!#7L8`!#7L5`!#7LV`!#7L5`!#7L?V!yy6S!#4M8W!y{6T!#4M8W!y}6T!#4M8W!z#6T!#4M5W!z%6T!#4M6!sW'X!t}6U!t}9X!t}6U!t}9X!t}6U!t}6X!t}6!%yU0!s}$!x$'!#6J$Y!#6J%X!#6J$WO3S3a!#6J5V!#6J6a!#6J5V!#6J6a!#6J5V!#6J6a!#6J5V!#6J6a!#6J5V!#6J6a!#6J5V!#6J6a!#6J5V!#6J6a!#6J5V!#6J6a!{O6V!#6J6a!yN6V!#6J6a!yL6V!#6J6a!yJ6V!#6J3a!yH6V!#6JQa!#6J8a!#6J8a!#6J8a!#6J9a!#6J=a!#6J8a!#6J8!%a,7!s=$!#6J6a!#6J8a!#6J8a!#6J5a!#6JVa!#6J5a!#6J?Z!yP6W!#3x8[!yR6X!#3x8[!yT6X!#3x5[!yV6X!#3x4!sU'!$-<6Y!tP9!$->6Y!tP6!$-@6!%yN-!s{$!v~'!#5H$]!#5H%\!#5H$[O3S3b!#5H5Z!#5H6b!#5H5Z!#5H6b!#5H5Z!#5H6b!#5H5Z!#5H6b!#5H5Z!#5H6b!#5H5Z!#5H6b!#5H5Z!#5H6b!#5H5Z!#5H6b!#5H5Z!#5H6b!zv6Z!#5H6b!yJ6Z!#5H6b!yH6Z!#5H3b!yF6Z!#5HQb!#5H8b!#5H8b!#5H8b!#5H9b!#5H=b!#5H8b!#5H8b!#5H8!%oP7!s=$!#5H6!%oR7!s=$!#5H3b!#5HVb!#5H5b!#5H?!#lc6[!#3K8!#[=6\!#3K5!#[?6\!#3K2!sS'!#Kl6]!s{6!#Kn6!%xu+!yh0!#4F$a!#4F%`!#4F$_O3S3c!#4F5^!#4F6c!#4F5^!#4F6c!#4F5^!#4F6c!#4F5^!#4F6c!#4F5^!#4F6c!#4F5^!#4F6c!#4F5^!#4F6c!#4F5^!#4F6c!#4F5^!#4F6c!#4F5^!#4F6c!zE6^!#4F6c!yF6^!#4F3c!yD6^!#4FQc!#4F8c!#4F8c!#4F8c!#4F9c!#4F=c!#4F8c!#4F8c!#4F8!%{O7!s=$!#4F6!%{Q7!s=$!#4F3c!#4FVc!#4F5c!#4F?!#9v6_!~v6!xX7`!xX+g0125S3d!tY,!~{%d!~{&c!~{%bO3S3e!~{6!%}I&S3fO5S3g!uI-e!#3%5!%}R&S3hO5S3i!sU1}!sU6~!sU%jO5S3k!sU0!#354!%}d&S3lO5S3m!sU17!sU68!sU%nO5S3o!sU1:!sU6;!sU%pO5S3q!sU1>!sU6?!sU%rO5S3s!sU1A!sU6C!sU%tO5S3u!sU1E!sU6F!sU%vO5S3w!sU1H!sU6M!sU%xO5S3y!sU1R!sU6T!sU%zO5S3{!sU1W!sU6!z5$S3|O5S3}!sR-]!sR6!z9$S3~O5S40O2S41O2S42O2S43O2S44O2S45O2S46O2S47O2S48O2S49O2S4:O2S4;!#4:2e!#4:,S4<!s@1!#4='S4=!s@1!#4@'S4>!s@1!#4C+S4?!sA1!#4F0S4@!sE1!#4I'S4A!s@0!#4L+S4B!s@1!#4O'S4C!s@1!#4R'S4D!s@1!#4U'S4E!s@1!#4X'S4F!s@1!#4['S4G!s=-!#4^1S4HO2S4IO2S4JO2S4KO2S4LO2S4MO2S4NO2S4OO2S4PO2S4QO2S4RO2S4SO2S4T!tA1!#5,'S4U!s=-!#50'S4VO2S4WO2Q3dQ3gQ4;g02<^S4X!#4p%d!#3~%3fp+01cp+01bf]g013j!+3U$!s8$O2S4YO1S4ZQ1AQ1BQ1DQ!s7%[O2S4\g014OS4]Q1HQ1!tA$^Q1Y!sO$!ud$_!s]'VO2!s?'WO2!+6o$S4`!s/'a!sN'!s\$bg0157S4cg015SS4d!t,%f1O3pB0000i202HapB0120S4eQ4bQ4c!si'!t-+pB1!sF$fQ!to&!wB$gQ!td,I!td,J!td,h!s/'i!t#&!tO&I!tO,!tI'j!tI1J!tI3kf1g0167S4lg016Qg0177!u_'O2Q4_eS4mO1S4nQ4hf4Q!s3%oQ4`Q1<Q1<g017XS4pg0188S4qg018dS4rg019PS4s!sI%:9S4t!sW$lO2S4uQ!s?$Q!s:&jQ1kO1O2!s6'kO2S4vO3O3g01:bS4wO2g01;NS4xQ4qO1O3S4yQ1=!s3$g01;nS4z!sw$z!t>%<LS4{Q1<f2O2S4|f2g01M?S4}Q1<O1O4f1Q!s2+S4~g01<jS50!s8$g01=HS5!s-$lS52!s;'>WS53g01?6S54Q54g01?VS55g01A>S56Q!sQ&Q53Q!sG$Q!sB%bS57!td%BMS58!uX$eO2S59g01M]g01CWS5:!s>$4O2S5;O4g01D:S5<O7S5=g00dVS5>Q54O1Q51!t77Q!tN9Q!tI$Q!tD&[!ve$C0S5?g01DZS5@!sD$!tJ%3O2S5AQ5;O3S5BO4Q!tM%CQ!tH+!t1FBO2S5DQ!t/$H\S5E!sB$!t5%AQ59O3S5F!sS'hO2O3S5G!t:&O8O8g01E=!t5,5O2S5Hg01E_f0f2Q!zd$FQS5Ig01G1S5JO2g00EVQ!s8%Qf0f2O2Q5JO3dg01H=!td%f1O3O4S5Ki214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!|]$4i254__x2!s4$5!t$$<!}U$ef1O2S5L!|u$[Q1Lf1f2O2O2S5M!}1'CQ1Lf2!xi&N!us$S5O!}F-!}L'4!s+$5f0p,1K!+>1$+01ap+01^O4S5Pi267__arith!tt$6i276__sat5!s6$7i28!s6%3!s6$8i29!s6%2!s6$9!s<':!s<%4!s6$:!sb';4cstr!s4$;Q4ZQ4\Q4^Q4aQ4eQ4fQ4gQ4iQ4jQ4kQ!~s$Q!~l+!}T&!}O'Q!}9%!v9$QQ!|l&!z~YA!yh%SlS5R!z+-HO2S5SQ11Q1UO!xQ$!zs&T!zsJ!z]%G!sv'xO2S5UO3S5VQ5?Q!t:&SQ1!zv$W!zf+Q5HQ5K!yZ%!yN%!yE%!y=%!sq$Af0Q1WO2S5X!+G/$!xp&1!xp&Y!xp$!tA$!#7=24f0!xe+]O2S5Z!xU%!wg%!x'%!x7/!x,/!w}&!t@&iQ1DQ1nO1S5[O2S5\!t9$e!xDa!x:cD!vy$A!wr+]!wr,]!vyIQ1Bf0O2!s0&1!v[4+01kp+01hO2!vXSS5^!v<Q!{]7!#:%$|!#9[-!vQaE!{k'!#7P$!+N=%2S5_O3!vl$!zY'S5`!vl,`!vlC!#4v0AQ1Cf0f1!zO&!s7&1!+P8$!z`2!#4Q&!+OB'p+01jO2!#PF$!wC$gO3!wCUa!wC%g02=lS5bQ!+-O&5!#@P&38!xf'!s?&d!s?'9!#6I0S5eQ5bQ!+1r&5f!s\'{O2Q!s\+2|!s\3g!#Bj%2fO2S5h!#Bj+2f!#Bj'2g!s\3!#Bg02f!#Bg35!#Bg&5d!#B_/5k!z#05bQ!+5o&5l!tG'r!u$0s!tJ3m!z]05b!+/\'5n!v:'@!sh/3C!sh3o!tF$e!s\&p!t8'e!tF0h!s\3q!t:$!+4o%5r!t+'1!t:02!s\3s!z,'!|I%pQ4qQ4r!#D>0mO2!s7'uQ!#D7$Q4wO2Q!#D,+5t!|}3!s+%{Q1<f4O2f2Q!#Cs/!s>$3O2O4S5u!}CD=Q!#BL@g01U6S5v!~%\_!~%'!+>w%2O3S5w!~%$!#BX&!#;XEQ5_!#:1&7S5x!u',!tgWV!sw0!sSB!ty%!#C?'7O8!#3rHi2<4__x!s:%<i2=4__x!sB%=!y/0!#B4$3O2S5yQ!+\:'2f3O2!#B=$4O2!~h$!#BH+z!sN+Q5OQ1xO!sT&!s`$3f4O2S5{Q5OO2!#BS<!s+$<!s+$=!#B_$!#58-20!#58%21!#=7'gp+01lO6S5|!#5E$i2>7!#BK$!#5>$>i2?!s7%30!s7$?i2@!s7&!vF%@i2A!s7&!vQ%Ai2B!s7&!#6B$Bi2C!s7&!#C3$Ci2D!s7&!#Cz$Di2E!s7&!#6o$Ei2F!s7&!#6\$Fi2G!s7&!#6y$Gi2H!s7&!tx%Hi2I!s7%4!tx%I!s+$;!vv&5\p+01c!vq'!s3$Q4[O2S5}Q1iO2O2eO=Q3dQ3iQ4:Q!#Tx-wQ1nQ3h!#Tx,Y!#<UT!#OX'Q4~!}ydQ!#LGK!#@>$!}n%!#L%'v!}i%~!#L%,!#<ZM5LQ!#J7-5N!sw$S60!zX=Q5P!su$!#D4N!#Cm~55Q!#H4Q~Q5UO3S61!#@@/!#CxF!#Gi-5Y!vJ$!#G_8Q!#GQ\wQ5[O2S6!s{%eQ5^Q!#?t&Q5cQ5eQ5fQ5gQ5hQ5iQ5jQ!#=P2lQ!#<x2nQ5oQ5pQ5qQ5rQ!#;@1!#:_,!#:/eQ!#8La!w[&!#8LO~!#8LS!#8D$!#8<55yQ!#7e-60!#7e/5{Q60!#7\JQ!#7-&!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$!#5Z062!#5Z,5}Q1w!#5M-kQ49!#5M/}Q1nQ3j!#5M,U!#5M~!#5M~!#5M$|O2O3S63!#5Mk|O2S64!#5M~!#5M~!#5ME63!#5M%5!#5Mc|!#5Mu}!#5M%6!#5M~!#5M~!#5M`5!#5MS!{b,!#5Mt4!#5M34!#5M~!#5MM6!#5M1}!#5M-mQ48!#5M-!#}9$3l!#5M,Q!#5M~!#5M~8Q1<Q22!#5M$7!#5Mj22O2S68!#5M~!#5M~!#5MF7!#5M%9!#5Mb22!#5Mt23!#5M%:!#5M~!#5M~!#5M`9!#5MT7!#5M|8!#5M38!#5M~!#5MM:!#5M023!#5M-oQ47!#5M/!$';$n!#5M,M!#5M~!#5M~!#5M$6!#5M$;!#5Mk6O2S6<!#5M~!#5M~!#5MF;!#5M%=!#5Mc6!#5Mu7!#5M%>!#5M~!#5M~!#5M`=!#5MT;!#5M|<!#5M3<!#5M~!#5MM>!#5M17!#5M-qQ46!#5M/:Q1nQ3p!#5M,I!#5M~!#5M~!#5M$9!#5M$?!#5Mk9O2S6@!#5M~!#5M~!#5MF?!#5M%A!#5Mc9!#5Mu:!#5M%B!#5M~!#5M~!#5M`A!#5MT?!#5M|@!#5M3@!#5M~!#5MMB!#5M1:!#5M-sQ45!#5M/!$GU$r!#5M,E!#5M~!#5M~!#5M$=!#5M$C!#5Mk=O2S6D!#5M~!#5M~!#5MFC!#5M%E!#5Mc=!#5Mu>!#5M%F!#5M~!#5M~!#5M`E!#5MTC!#5M|D!#5M3D!#5M~!#5MMF!#5M1>!#5M-uQ44!#5M/AQ1nQ3t!#5M,A!#5M~!#5M~!#5M$@!#5M$G!#5Mk@O2S6H!#5M~!#5M~!#5MFG!#5M%I!#5Mc@!#5MuA!#5M%J!#5M~!#5M~!#5M`I!#5MTG!#5M|H!#5M3H!#5M~!#5MMJ!#5M1A!#5M-wQ43!#5M/EQ1nQ3v!#5M,=!#5M~!#5M~!#5M$D!#5M$K!#5MkDO2S6L!#5M~!#5M~!#5MFK!#5M%M!#5McD!#5MuE!#5M%N!#5M~!#5M~!#5M`M!#5MTK!#5M|L!#5M3L!#5M~!#5MMN!#5M1E!#5M-yQ42!#5M/!$q=$x!#5M,9!#5M~!#5M~!#5M$G!#5M$O!#5MkGO2S6P!#5M~!#5M~!#5MFO!#5M%Q!#5McG!#5MuH!#5M%R!#5M~!#5M~!#5M`Q!#5MTO!#5M|P!#5M3P!#5M~!#5MMR!#5M1H!#5M-{Q41!#5M/RQ1nQ3z!#5M,5!#5M~!#5M~!#5M$Q!#5M$S!#5MkQO2S6T!#5M~!#5M~!#5MFS!#5M%U!#5McQ!#5MuR!#5M%V!#5M~!#5M~!#5M`U!#5MTS!#5M|T!#5M3T!#5M~!#5MMV!#5M1R!#5M-}Q40!#5M/WQ1nQ3|!#5M,1!#5M~!#5M~!#5M$V!#5M$W!#5MkVO2S6X!#5M~!#5M~!#5MFW!#5M%Y!#5McV!#5MuW!#5M%Z!#5M~!#5M~!#5M`Y!#5MTW!#5M|X!#5M3X!#5M~!#5MMZ!#5M1W!#5M&!#5D-]Q1nQ3~!#5D,0!#5D~!#5D~!#5D$\!#5D$[!#5Dk\O2S6\!#5D~!#5D~!#5DF[!#5D%]!#5Dc\!#5Du]!#5D%^!#5D~!#5D~!#5D`]!#5DT[!#5D|\!#5D3\!#5D~!#5DM^!#5D1]!#5D%O4!s$9Q3dQ4TQ4W!s/$<Q4S!#5n/!%Wx%!#5n+p+01N!#5q~!#5q~!#5q$a!#5q$_!#5qkaO2S6`!#5q~!#5q~!#5qF_!#5q%a!#5qca!#5qub!#5q%b!#5q~!#5q~!#5q`a!#5qT_!#5q|`!#5q3`!#5q~!#5qMb!#5q1b!#R^,4=Q4R!#5P/!%f0%!#5P0J!#5P~!#5P~!#5P$l!#5P$c!#5PklO2S6d!#5P~!#5P~!#5PFc!#5P%e!#5Pcl!#5Pum!#5P%f!#5P~!#5P~!#5P`e!#5PTc!#5P|d!#5P3d!#5P~!#5PMf!#5P1m!#5P->Q4Q!#5P/!%t@%!#5P0F!#5P~!#5P~!#5P$p!#5P$g!#5PkpO2S6h!#5P~!#5P~!#5PFg!#5P%i!#5Pcp!#5Puq!#5P%j!#5P~!#5P~!#5P`i!#5PTg!#5P|h!#5P3h!#5P~!#5PMj!#5P1q!#5P-?Q4P!#5P/!&&P&!#5Q0B!#5Q~!#5Q~!#5Q$u!#5Q$k!#5QkuO2S6l!#5Q~!#5Q~!#5QFk!#5Q%m!#5Qcu!#5Quv!#5Q%n!#5Q~!#5Q~!#5Q`m!#5QTk!#5Q|l!#5Q3l!#5Q~!#5QMn!#5Q1v!#5Q-@Q4O!#5Q/!&8`-!#5U+f}!#5R~!#5R~!#5R$w!#5R$o!#5RkwO2S6p!#5R~!#5R~!#5RFo!#5R%q!#5Rcw!#5Rux!#5R%r!#5R~!#5R~!#5R`q!#5RTo!#5R|p!#5R3p!#5R~!#5RMr!#5R1x!#5R-AQ4N!#5R/!&Fm%!#5M,y!#5M~!#5M~!#5M$y!#5M$s!#5MkyO2S6t!#5M~!#5M~!#5MFs!#5M%u!#5Mcy!#5Muz!#5M%v!#5M~!#5M~!#5M`u!#5MTs!#5M|t!#5M3t!#5M~!#5MMv!#5M1z!#5M-BQ4M!#5M-!&Tz&!#5M,u!#5M~!#5M~!#5M$~!#5M$w!#5Mk~O2S6x!#5M~!#5M~!#5MFw!#5M%y!#5Mc~!#5Mt30!#5M%z!#5M~!#5M~!#5M`y!#5MTw!#5M|x!#5M3x!#5M~!#5MMz!#5M030!#5M-CQ4L!#5M/!&c/%!#5M,q!#5M~!#5M~8Q1<Q34!#5M${!#5Mj34O2S6|!#5M~!#5M~!#5MF{!#5M%}!#5Mb34!#5Mu5!#5M%~!#5M~!#5M~!#5M`}!#5MT{!#5M||!#5M3|!#5M~!#5MM~!#5M15!#5M-DQ4K!#5M/!&q<%!#5M,m!#5M~!#5M~!#5M$!%m#$70!#5Mk6O2S71!#5M~!#5M~!#5ME70!#5M$72!#5Mc!%m#u3!%m#%73!#5M~!#5M~!#5M_!w[&!#5MN!{b,!#5Ms71!#5M271!#5M~!#5ML73!#5M1!%m#-4EQ4J!#5M/!'#I%!#5M,i!#5M~!#5M~!#5M$;!#5M$4!#5Mk;O2S75!#5M~!#5M~!#5MF4!#5M%6!#5Mc;!#5Mu<!#5M%7!#5M~!#5M~!#5M`6!#5MT4!#5M|5!#5M35!#5M~!#5MM7!#5M1<!#5M-FQ4I!#5M/!'5V%!#5M,e!#5M~!#5M~!#5M$!%m#$78!#5Mk=O2S79!#5M~!#5M~!#5MF8!#5M%:!#5Mc!%m#u3!%m#%7;!#5M~!#5M~!#5M`:!#5MT8!#5M|9!#5M39!#5M~!#5MM;!#5M1!%m#-4GQ4H!#5M/!'Cc%!#5M,a!#5M~!#5M~!#5M$A!#5M$<!#5MkAO2S7=!#5M~!#5M~!#5MF<!#5M%>!#5McA!#5MuB!#5M%?!#5M~!#5M~!#5M`>!#5MT<!#5M|=!#5M3=!#5M~!#5MM?!#5M1BO!%3;4!'Qj0!#5J,`!#5J~!#5J~!#5J$E!#5J$@!#5JkEO2S7A!#5J~!#5J~!#5JF@!#5J%B!#5JcE!#5JuF!#5J%C!#5J~!#5J~!#5J`B!#5JT@!#5J|A!#5J3A!#5J~!#5JMC!#5J1FO!%3AEUQ4V!#5k/!'_S%!#5e+p+01R!#5h~!#5h~!#5h$!%m?$7D!#5hkGO2S7E!#5h~!#5h~!#5hFD!#5h%F!#5hc!%m?u3!%m?%7G!#5h~!#5h~!#5h`F!#5hTD!#5h|E!#5h3E!#5h~!#5hMG!#5h1H!#D46!'m]%!#5G0!&zB~!&zB~!&zB$3?!#5G$H!#5Gk?O2S7I!#5G~!#5G~!#5GFH!#5G%J!#5Gc?!#5GuJ!#5G%K!#5G~!#5G~!#5G`J!#5GTH!#5G|I!#5G3I!#5G~!#5GMK!#5G1J!#D1/i2J3H28!uX$Ji2K3H27!s3$Kf1f0O2n211100001012!s/$0!'\a$Ki2L3H26!s3$L!sSBLi2M3H!vm&M!sSBMi2N3H!wH&N!sSBNi2O3H!w{&O!sSBOi2P3H2!'pn$P!sSBPi2Q3H2!'qQ$Q!sSBQi2R3H2!s3%R!sSBRi2S3H19!s3$S!sSBSi2T3H1!wh%T!sSBTi2U3H1!x0%U!sSBUi2V2H!uV%V!sR=i2W3H1!xV%Wi2X3H1!x6%X!t-BXi2Y3H1!x6%Y!sSBYi2Z3H1!x6%Z!sSBZi2[3H1!x6%[!sSB[i2\3H1!u^%\!sSB\i2]3H1!s3%]!sSB]i2^2H!x5%^!sRB^i2_2H!x4%_!sR'0!sR9_i2`2H!x3%`!sRB`i2a2H!wd%a!tRBai2b2H!x'%b!sRBbi2c2H!w$%c!y3?d2H!xP%di2e2H!x/%e!sX?f2H!t2%fi2g1H!s1$g!sW+0!sW3Q1RQ!1<T%Q1_f;Q1`f:O1f9O3S7Lf8O3!sH$!1<c8Q7LO5Q!1<_,Q7LO3O2O2S7MeQ7Mei2h3HF!#8U$hi2i3HH!#6?$i!u@%!ux%!s+$Vi2j2Hd!s2$ji2k3Hb!yl%ki2l3Hb!uL%li2m5regs!s5%mi2n2bs!s2$ni2o1b!s1$oi2p1m!s1$po").
Qed.

(* the frame cells between two memories DI relates to the same m1 (a callee's run: DI's write set GDo misses the frame
   [SP, sp)) *)
Lemma frame_DI2D : forall m1 m m' X X' (regs0 : bvmap 5 word),
  DI m1 m X -> DI m1 m' X' ->
  FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m ->
  FRMSD sp m' regs0 /\ SPLD S p flush sp m' /\ SPLD176 S sp m'.
Proof.
  intros m1 m m' X X' regs0 (_ & HR1 & _) (_ & HR2 & _) H3.
  pose proof HR1 as (_ & _ & _ & _ & _ & _ & (_ & _ & HAG1 & _ & _) & HC1).
  pose proof HR2 as (_ & _ & _ & _ & _ & _ & (_ & _ & HAG2 & _ & _) & HC2).
  pose proof HC1 as (_ & _ & _ & _ & Eo1 & Hao1 & _). pose proof HC2 as (_ & _ & _ & _ & Eo2 & Hao2 & _).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO, DEFL_FR6a in *.
  set (F := GDo S p zp ds sp K FR (ds_strm X) ++ GDo S p zp ds sp K FR (ds_strm X')).
  assert (Hag : agree_out F m m').
  { intros x Hx. unfold F in Hx.
    pose proof (HAG1 x ltac:(intro H; apply Hx; apply in_franges_appA; left; exact H)) as E1.
    pose proof (HAG2 x ltac:(intro H; apply Hx; apply in_franges_appA; right; exact H)) as E2. congruence. }
  assert (Hd : forall a (w : nat), sp - 336 <= a -> a + Z.of_nat w <= sp -> disj_franges F a (Z.of_nat w)).
  { intros a w H1 H2 x Hx Hin. unfold F in Hin. apply in_franges_appA in Hin.
    destruct Hin as [Hin|Hin];
      [apply (out_GDo _ _ _ _ _ _ _ _ _ _ _ HH (ds_strm X) x Hin ltac:(lia))
      | apply (out_GDo _ _ _ _ _ _ _ _ _ _ _ HH (ds_strm X') x Hin ltac:(lia))]; unfold FR, DEFL_FR6a; lia. }
  unfold FRMSD, SPLD, SPLD176, DEFL_FR6a in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat split; (eapply cell_agree_out; [exact Hag | apply Hd; cbn; lia | lia | cbn; lia | assumption]).
Qed.

(* the same with the three as one conjunction (so a chain of stores is one apply per store) *)
Lemma frame_keep3D : forall m (b : Z) bs (regs0 : bvmap 5 word),
  0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 -> (b + Z.of_nat (length bs) <= sp - K \/ sp <= b) ->
  FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m ->
  FRMSD sp (wbytes m (zw b) bs) regs0 /\ SPLD S p flush sp (wbytes m (zw b) bs) /\ SPLD176 S sp (wbytes m (zw b) bs).
Proof. intros m b bs regs0 Hb0 Hb1 Hd (H1 & H2 & H3). apply frame_keepD; assumption. Qed.

(*         1.4: SPLD144 (strm + 24 at SP + 144) across the same stores and callee runs *)
Lemma frame144_keepD : forall m (b : Z) bs,
  0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 -> (b + Z.of_nat (length bs) <= sp - K \/ sp <= b) ->
  SPLD144 p sp m -> SPLD144 p sp (wbytes m (zw b) bs).
Proof.
  intros m b bs Hb0 Hb1 Hd H1.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO, DEFL_FR6a in *. unfold SPLD144, DEFL_FR6a in *.
  apply cell_write_other; [assumption | lia | cbn; lia | lia | lia | cbn; lia].
Qed.

Lemma frame144_DI2D : forall m1 m m' X X', DI m1 m X -> DI m1 m' X' -> SPLD144 p sp m -> SPLD144 p sp m'.
Proof.
  intros m1 m m' X X' (_ & HR1 & _) (_ & HR2 & _) H3.
  pose proof HR1 as (_ & _ & _ & _ & _ & _ & (_ & _ & HAG1 & _ & _) & HC1).
  pose proof HR2 as (_ & _ & _ & _ & _ & _ & (_ & _ & HAG2 & _ & _) & HC2).
  pose proof HC1 as (_ & _ & _ & _ & Eo1 & Hao1 & _). pose proof HC2 as (_ & _ & _ & _ & Eo2 & Hao2 & _).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO, DEFL_FR6a in *.
  set (F := GDo S p zp ds sp K FR (ds_strm X) ++ GDo S p zp ds sp K FR (ds_strm X')).
  assert (Hag : agree_out F m m').
  { intros x Hx. unfold F in Hx.
    pose proof (HAG1 x ltac:(intro H; apply Hx; apply in_franges_appA; left; exact H)) as E1.
    pose proof (HAG2 x ltac:(intro H; apply Hx; apply in_franges_appA; right; exact H)) as E2. congruence. }
  assert (Hd : forall a (w : nat), sp - 336 <= a -> a + Z.of_nat w <= sp -> disj_franges F a (Z.of_nat w)).
  { intros a w H1 H2 x Hx Hin. unfold F in Hin. apply in_franges_appA in Hin.
    destruct Hin as [Hin|Hin];
      [apply (out_GDo _ _ _ _ _ _ _ _ _ _ _ HH (ds_strm X) x Hin ltac:(lia))
      | apply (out_GDo _ _ _ _ _ _ _ _ _ _ _ HH (ds_strm X') x Hin ltac:(lia))]; unfold FR, DEFL_FR6a; lia. }
  unfold SPLD144, DEFL_FR6a in *.
  eapply cell_agree_out; [exact Hag | apply Hd; cbn; lia | lia | cbn; lia | assumption].
Qed.

(** * Facts of deflate()'s entry memory outside its write regions, at a stage memory (DI's BR half: agree_out Fd mem m):
    the gzip record's cells and their shadow *)
Lemma disj_zrf_of_gzxD : forall L a n,
  disj_franges (gzx_regionsA S p zp ds sp K L) a n -> disj_franges (ZRF K S sp p zp ds) a n.
Proof.
  intros L a n H x Hx Hin. apply (H x Hx). unfold gzx_regionsA. apply in_franges_appA. left.
  unfold ZRF, ds6_SIZE, ds6a_SIZE in *. cbn [in_franges] in Hin |- *. exact Hin.
Qed.

Lemma cell_mD : forall m1 m X a (w : nat) v,
  DI m1 m X -> disj_franges (ZRF K S sp p zp ds) a (Z.of_nat w) -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  cell s6a_segs mem a w v -> cell s6a_segs m a w v.
Proof.
  intros m1 m X a w v (HB & _ & _) Hd Ha Haw Hc.
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & Hag & _ & _ & _).
  exact (cell_agree_out _ _ _ _ _ _ _ Hag Hd Ha Haw Hc).
Qed.

Lemma shz_mD : forall m1 m X P n,
  DI m1 m X -> 0 <= P -> 0 < n -> P + n <= 2 ^ 47 -> shz s6a_segs mem P n -> shz s6a_segs m P n.
Proof.
  intros m1 m X P n (HB & _ & _) HP Hn HPn Hz.
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & Hag & _ & _ & _).
  pose proof (DeflKitA6a.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  apply (shz_agree _ _ _ _ _ _ HP Hn Hag); [|exact Hz].
  apply DeflKitA6a.nogap_apart_shadow; [| lia | lia | lia].
  intros x Hx. unfold DeflKit6a.Fd, ZRF in Hx. cbn [in_franges] in Hx.
  unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in *.
  destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]];
    [clear - Hx A0 | clear - Hx A1 | clear - Hx A2 | clear - Hx A3 | clear - Hx A4 | clear - Hx A5
    | clear - Hx A6 | clear - Hx A7]; lia.
Qed.

(** * AF6a across a store into deflate()'s write regions (the state, the pending buffer, the stream): application
    memory, outside the image *)
Lemma AF_wbytes_ZD : forall (m : word -> option byte) (b : Z) bs,
  AF m -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  (forall x, b <= x < b + Z.of_nat (length bs) -> in_franges (ZRF K S sp p zp ds) x) ->
  AF (wbytes m (zw b) bs).
Proof.
  intros m b bs HAF Hb0 Hb1 HZ.
  pose proof (DeflKitA6a.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. cbn in Hx. specialize (HZ x ltac:(lia)). unfold ZRF in HZ. cbn [in_franges] in HZ.
    unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in *.
    destruct HZ as [Hx'|[Hx'|[Hx'|[Hx'|[Hx'|[Hx'|[Hx'|[Hx'|[]]]]]]]]];
      [clear - Hx' A0 | clear - Hx' A1 | clear - Hx' A2 | clear - Hx' A3 | clear - Hx' A4 | clear - Hx' A5
      | clear - Hx' A6 | clear - Hx' A7]; lia.
  - intros x [Hx|[]] Hi. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x); [apply HZ; lia | exact Hi].
Qed.

(** * The scalar stores the stages make (       's DflA6a_1 statements, restated here so the G2 walks do not wait on
    that file; a later switch of import is mechanical): status (S + 8), last_flush (S + 76), the stream's adler
    (strm + 96), and an inline put_byte (U: Defl6w_4.DI_put_byte) *)
Local Abbreviation BRm := (BR s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc
                              (DeflKit6a.Fd S p zp ds sp K) mem S p PBL).
Local Ltac other9D A := apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.
Local Ltac scalar_headD UPD :=
  intros m s v HB; pose proof HB as (A & B & C & D & E & G & H & I & J);
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6_SIZE, dsl_SIZE; try lia; exact A|];
  split; [unfold ds6a_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9D D|];
  split; [dsred; exact E|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
          [exact G | intros x Hx; apply (HFS_d S p zp ds sp K); cbn in Hx; unfold ds6_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact H|]; split; [apply mapped_wbytes; exact I|];
  intros x Hx; apply wbytes_grows; exact (J x Hx).

Lemma BR_st_statusD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 8)) (Z_to_le_bytes 4 v)) (set_status s v).
Proof. scalar_headD (dsl_upd_status s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.
Lemma BR_st_last_flushD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 76)) (Z_to_le_bytes 4 v)) (set_last_flush s v).
Proof. scalar_headD (dsl_upd_last_flush s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.

Local Ltac di_scalarD BRL :=
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BRL; exact HB
  | split; [ dsred; eapply (RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].

Lemma DI_st_statusD : forall m1 m X v a, DI m1 m X -> a = S + 8 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_status X v).
Proof. di_scalarD BR_st_statusD. Qed.
Lemma DI_st_last_flushD : forall m1 m X v a, DI m1 m X -> a = S + 76 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_last_flush X v).
Proof. di_scalarD BR_st_last_flushD. Qed.

Lemma cset_adler_ioD : forall st v,
  cs_input (cset_adler st v) = cs_input st /\ cs_out_rev (cset_adler st v) = cs_out_rev st /\ cs_avail_out (cset_adler st v) = cs_avail_out st.
Proof. intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_adlerD : forall m1 m X v a, DI m1 m X -> a = strm + 96 -> 0 <= v < 2 ^ 64 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_strm X (cset_adler (ds_strm X) v)).
Proof.
  intros m1 m X v a HDI -> Hv. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_adler_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_adler s6a_segs m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

(* one inline put_byte: pending := pending + 1, then pending_buf[pending] := c *)
Lemma DI_put_byteD : forall m1 m X v a1 a2 c c',
  DI m1 m X -> a1 = S + 40 -> v = ds_pending X + 1 -> a2 = PB + ds_pending X -> 0 <= ds_pending X < PBL ->
  c' mod 2 ^ 8 = c mod 2 ^ 8 ->
  DI m1 (wbytes (wbytes m (zw a1) (Z_to_le_bytes 8 v)) (zw a2) (Z_to_le_bytes 1 c)) (put_byte X c').
Proof.
  intros m1 m X v a1 a2 c c' HDI Ha1 Hv Ha2 Hp Hc. subst v.
  pose proof (DI_st_pending _ _ _ _ _ _ _ _ _ _ _ HH m1 m X (ds_pending X + 1) a1 HDI Ha1) as H1.
  pose proof (DI_st_pb _ _ _ _ _ _ _ _ _ _ _ HH m1 _ (set_pending X (ds_pending X + 1)) a2 (ds_pending X) c c' H1 Ha2 Hp Hc)
    as H2.
  eapply DI_eqst; [exact H2|]. unfold put_byte. destruct X. reflexivity.
Qed.

End Walk.
End FXG.
