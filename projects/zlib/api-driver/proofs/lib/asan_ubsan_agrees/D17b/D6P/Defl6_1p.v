(*                   (zlib 1.4): the P twin of flush's 1.4             (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table                          md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflKit6p Defl6Apip.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Defl6_1p () := KReplay.lz_vm "#$z\C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00C<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b3D6P8Defl6_1p3FXG4Walk:dstat_liveC:!t,Z8ZlibSpec6zmodel<DeflateState9ds_statusI!u}+4Init5Logic2eq00C8!tH[PropExec4getrK!vaD!wv>1Z!wo/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zw!sp_8DSLayout6p_strm!xE\!yL+9DeflKit6p7DI_init!szj6Apip8DEFL_K6p!s{e!{E+4FR64!uoo2DI!z}83and00!wu_7BitsLib2BR!u#a2DP5DPImg5psegs!utpFdC56Stdlib6ZArith6BinInt1Z3mul!#3@x>ds_lit_bufsize!uGpRZ!#5D|window!t-y7ds_prev!t+}head!t+}strmI!#7&>0!w^~_!y]`!t-@<ds_hash!t1$!#;/9x00!s@29Datatypes6option00I!#;QZ6CatSim6msteps!#<Bgmks!#88e6Segs6p7s6p_rom!#@Sv3FRM!#7&_RomRead9rom_clear!#5E<sub!sC=pow!xQ<4bool!#8z`9!#>c$Tac6reg_inK!t;<list!#@_3!sF31K!t{A2!t{_6MemRel9!s7$_out!v8=prod00K!sFA1!#<Tf6BR_out!#B>g;dsl_scalars!swh:dsl_arrays!#4Tk9TreeM!s0$tree_len!t{i9dsl_pendA!y;f6mapped!tgh8dsl_SIZE!sth=p!u[$ing_bufC!#D27notK!#8#B!|Yg5cell!x+i8p!#@5%!u/<3na!#3G>!sE$1!zel6ZIface7arr_len!s~xget!#Mnjprev!srkhea!{_aZ!#4>&z!#4>i!sw'9zsl_inpu!#>De<DeflBlkApi6p8zsl_outA!#IJn6RZmisc!syo3CST!uqr5rod!#RIf!ts-GDo!|>s3arr!#GOx8cs!yi&!#A{;ad!#P|<6of_natC!#6m;length!u2y:cs_out_!#N>{<cs_avai!|'$!uz<2le!#]]?1!#:D76eq_ind!z8o<region_facts!t}>t!#4<g6zp!#CAc!sr'5zp_in!v&o9dsh_flush!s|o8!#AN$_i!#Pa7!#bx$0C4!w@&9micromega;ZifyClasses;rew_iff!zu$!sm2Peano2lt!siB5mkrelI!#>J?0!xo34Znat5Nat2Z6inj_lt!#e572eq01I!tN5:ZM!tY,!sw$!vj$!#SJ=!#LB$0K!sr56VarMap1t!t88!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'!w`7!su%5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#Q]A1!sxA=!sx0C!xo<4find!#9P;3fs!#9m,5Lists7ListDef3nth!#>fq3ZRF!tZ=snd!#nN@;bv_unsigne!#8Aj6Apip4dp_S!swo7d!#ndo!sz$5d!#8+m!sx+za!#G{ip_zalloc!totf!toh8zp_zfree!#`8v9frame_img!#dS8or00C;!tFp7dfh_img!#d?d9u64_range!w/h:zsl!xy'!#Usd4cell!#O]l!xp%!sulstate!xGa2DP2Zd4DS6p9ds!#z{&!#EL:7add_0_r!tBl;!tB&atus!|$xmask_!x3$!|$78!#I5$_rC3!#8F$7tactics<f_equal_help!#A2?2!#>CD2!#>CH!#?5E3!sIE!#}7o8apart_ij!zr_:FillWinMem5!sv$!#=kq:zr_!#MJ$sK!#?196Forall02I!~q_!#m>$8sideco!$$0b!st+c_deno!#N@_!#o$+3mkE!#@o<app!t5i6NoVa!#dc`!ss,2F!#qui3F0'K!xOo1K!$:V?5Instr;branch_!sX&!|7_!$3t+4e!#3?$!sto1!v:p5!stp3!stf6!~c%!w|V2!sXT5!#R2E8!sJF7!#C775False!#3f`!$:Y-!#rb`!#AA%<cell_read_a!#_,<6modulo!sF<9mod_small!v<F5!#;5D7!#<JH3!#E~d3rdn!#t?C1!$Fh:?!s<26BvBase=bytes_le_to_Z!v1F3!#?s?3!shF6!#Xo;:comparison!#~v=!sL/2!#<_B1!#;ie9scs!#;jn=!tj%_of_rev!#^}73a!#7rs3!u3i7pins_okI!tjo!#3okvv!u\i8vb_go!#?Hk8f!sup7rg!su$I!#:Rl!#Dyf7flat_ok!sqf6sok_ok!#4{J>Riscv!sE+8store!tXb!w5,>symex_!s{'!#;x2!#k4%e!#jJEe!#kXA7!#lC%!sMB9and_morph!#Pc8!#m,$fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#n'Dapp!v@>9is_nonneg!#=R;>pow_po!sND:pow!sJC6to_na!#7xi8!}G&!~>j;!z/&ound!#^uq3dfC!#Fie9sym!#[D$!$Y3A3!#4Rfsentry00K!srm1I!u{p!#6=f3run!yVj!uZ$!ti%!$Mm=N00!#n,@5bv_eq!#8hfregs!#8hj_reg!#<7jchang!#Kd`!st-sr_pi!$B#`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#Gtd!vF+_lo!#lr\7CatExec6wbytes!#MRRZ_to_le_!sc%!$,MnDI_st_top!uQdD!$5Q$_!tz0!$'99x!#MEa!#TV$@cell_write_other!#eEiSlow6_1pB!t--same_!#=\`!$U<&@!$U<'_!x|&!wA\StoreOk<!sn%_grows!#lm;tra!#39g6s!$FJc!#4y+:!$VG$_sub!y$g!s7$_out!vy'!sze>!sz,refl!ttgsub_franges_here!wy,7!#FC%?Relation!$6C+flexivity!sTEBPreOrder_R!s]&e!#Eu;;le_preorder".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Definition FR64 : Z := 64.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Record DFH (ROM : (word -> option byte) -> Prop) (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs)
           (ds : deflate_state) (flush : Z) (ra : word) (sp : Z) : Prop := {
  dfh_K : DKH ROM mem S p zp ds flush ra sp DEFL_K6p FR64;
  dfh_P : DPTRS S p zp;
  dfh_I : 0 < zp_in zp \/ cs_avail_in (ds_strm ds) = 0;
  dfh_img : rom_clear mem AddrP.img_lo AddrP.a___init_ssp_1 }.

(* [comment removed for export] *)
Definition dfC : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrP.f_deflate + 0x70)); (addr! (AddrP.f_deflate + 0xe4)); (addr! (AddrP.f_deflate + 0xf0)); (addr! (AddrP.f_deflate + 0x11c)); (addr! (AddrP.f_deflate + 0x170)); (addr! (AddrP.f_deflate + 0x1a0)); (addr! (AddrP.f_deflate + 0x1cc)); (addr! (AddrP.f_deflate + 0x320));
       (addr! (AddrP.f_deflate + 0xcc4)); (addr! (AddrP.f_deflate + 0xccc)); (addr! (AddrP.f_deflate + 0xcd4)); (addr! (AddrP.f_deflate + 0xd44)); (addr! (AddrP.f_deflate + 0xd98)); (addr! (AddrP.f_deflate + 0xda4)); (addr! (AddrP.f_deflate + 0xe4c)); (addr! (AddrP.f_deflate + 0xe54)); (addr! (AddrP.f_deflate + 0xf50)); (addr! (AddrP.f_deflate + 0xfcc));
       AddrP.f_flush_pending; (addr! (AddrP.f_flush_pending + 0x24)); (addr! (AddrP.f_flush_pending + 0x48)); (addr! (AddrP.f_flush_pending + 0x90));
       AddrP.f__tr_flush_bits; AddrP.f_memcpy; AddrP.f_deflate_slow] [].

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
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
Local Abbreviation SP := (sp - 64).
Hypothesis HF : DFH ROM mem S p zp ds flush ra sp.
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6p FR64 := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp DEFL_K6p FR64).
Local Abbreviation BRm := (BR DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc (DeflKit6p.Fd S p zp ds sp DEFL_K6p) mem S p PBL).
Local Abbreviation RZ := (DeflKit6p.RZ ROM mem S p zp ds sp DEFL_K6p FR64).
Local Abbreviation GD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.GD S p zp ds sp DEFL_K6p FR64).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DEFL_K6p FR64).

Let HL : ZRH6p DEFL_K6p mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac other9 A :=
  apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.

Local Ltac scalar_head UPD :=
  intros m s v HB; pose proof HB as (A & B & C & D & E & G & H & I & J);
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6p_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6p_SIZE, dsl_SIZE; try lia; exact A|];
  split; [unfold ds6p_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9 D|];
  split; [dsred; exact E|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia); [exact G | intros x Hx; apply (HFS_d S p zp ds sp DEFL_K6p); cbn in Hx; unfold ds6p_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact H|]; split; [apply mapped_wbytes; exact I|];
  intros x Hx; apply wbytes_grows; exact (J x Hx).

Lemma BR_st_last_flush : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 76)) (Z_to_le_bytes 4 v)) (set_last_flush s v).
Proof. scalar_head (dsl_upd_last_flush DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_status : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 8)) (Z_to_le_bytes 4 v)) (set_status s v).
Proof using HH. scalar_head (dsl_upd_status DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_wrap : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 48)) (Z_to_le_bytes 4 v)) (set_wrap s v).
Proof using HH. scalar_head (dsl_upd_wrap DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Local Ltac di_scalar BRL :=
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BRL; exact HB
  | split; [ dsred; eapply (RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia] | dsred; exact HS3 ] ].

Lemma DI_st_last_flush : forall m1 m X v a, DI m1 m X -> a = S + 76 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_last_flush X v).
Proof. di_scalar BR_st_last_flush. Qed.
Lemma DI_st_status : forall m1 m X v a, DI m1 m X -> a = S + 8 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_status X v).
Proof using HH. di_scalar BR_st_status. Qed.
Lemma DI_st_wrap : forall m1 m X v a, DI m1 m X -> a = S + 48 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_wrap X v).
Proof using HH. di_scalar BR_st_wrap. Qed.

(* [comment removed for export] *)
Lemma cset_adler_io : forall st v,
  cs_input (cset_adler st v) = cs_input st /\ cs_out_rev (cset_adler st v) = cs_out_rev st /\ cs_avail_out (cset_adler st v) = cs_avail_out st.
Proof using . intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_adler : forall m1 m X v a, DI m1 m X -> a = strm + 96 -> 0 <= v < 2 ^ 64 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_strm X (cset_adler (ds_strm X) v)).
Proof using HH.
  intros m1 m X v a HDI -> Hv. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_adler_io (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_adler DPImg.psegs m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition HREGS (R : bvmap 5 word) : Prop :=
  getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 9 = zw strm /\ getr R 22 = zw flush.

Lemma HREGS_via : forall R R' L,
  HREGS R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  forallb (fun r : reg => negb (reg_in r L)) [8; 2; 9; 22]%bv = true ->
  HREGS R'.
Proof using .
  intros R R' L (A8 & A2 & A9 & A20) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X8 & X2 & X9 & X20 & _).
  unfold HREGS. rewrite !Hfr by assumption. repeat split; assumption.
Qed.

(* [comment removed for export] *)
Definition HPINS : list (Z * expr) :=
  [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)].
Definition dVB : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (35%nat, 2 ^ 63)].

(* [comment removed for export] *)
Definition FRM (m : word -> option byte) (regs0 : bvmap 5 word) : Prop :=
  cell DPImg.psegs m (SP + 56) 8 (bv_unsigned (getr regs0 1))
  /\ cell DPImg.psegs m (SP + 48) 8 (bv_unsigned (getr regs0 8))
  /\ cell DPImg.psegs m (SP + 40) 8 (bv_unsigned (getr regs0 9))
  /\ cell DPImg.psegs m (SP + 32) 8 (bv_unsigned (getr regs0 18))
  /\ cell DPImg.psegs m (SP + 24) 8 (bv_unsigned (getr regs0 19))
  /\ cell DPImg.psegs m (SP + 16) 8 (bv_unsigned (getr regs0 20))
  /\ cell DPImg.psegs m (SP + 8) 8 (bv_unsigned (getr regs0 21))
  /\ cell DPImg.psegs m SP 8 (bv_unsigned (getr regs0 22)).

Lemma FRM_keep : forall m1 m X regs0, DI m1 m X -> FRM m1 regs0 -> FRM m regs0.
Proof using HH.
  intros m1 m X regs0 HDI (C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22). unfold FRM.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
  repeat split; (eapply (top_keep _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | eassumption | unfold FR64; lia | unfold FR64; cbn; lia]).
Qed.

(* [comment removed for export] *)
Lemma img_DI : forall m1 m X lo hi, DI m1 m X -> rom_clear m1 lo hi -> AddrP.img_lo <= lo -> hi <= AddrP.a___init_ssp_1 -> rom_clear m lo hi.
Proof using HH.
  intros m1 m X lo hi (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & HAG & _) & (_ & _ & _ & _ & Eout & Hao & Hol)) & _) HR Hlo Hhi x Hx.
  rewrite (HAG x); [apply HR; exact Hx|]. intros Hin.
  exact (GDo_img _ _ _ _ _ _ _ _ _ _ _ HH _ _ Hin ltac:(lia) ltac:(unfold IMG6P_LO, IMG6P_HI; lia)).
Qed.


(* [comment removed for export] *)
Lemma frame_img : sp - 416 + 416 <= AddrP.img_lo \/ AddrP.a___init_ssp_1 <= sp - 416.
Proof using HH.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 0 ltac:(lia)) as M0. unfold ZRF, DEFL_K6p in M0. cbn [nth fst snd] in M0.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold DEFL_K6p in Hsp.
  destruct (mapped_clear_apart mem (sp - 416) 416 AddrP.img_lo AddrP.a___init_ssp_1 (dfh_img _ _ _ _ _ _ _ _ _ HF) M0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as [A|[A|[A|A]]]; lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via _ _ _ HRG Hfr); reflexivity.

Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia] ].

(* [comment removed for export] *)
Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs dfC fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Ltac run fuel dirs rds vbx pvx := run_gen HPINS fuel dirs rds vbx pvx.

(* [comment removed for export] *)
Ltac open_di HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6p_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped, DEFL_K6p in MF;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let PS := fresh "PS" in let Pstrm := fresh "Pstrm" in let Pin := fresh "Pin" in let Pza := fresh "Pza" in let Pzf := fresh "Pzf" in
  pose proof (dp_S _ _ _ HP) as PS; pose proof (dp_strm _ _ _ HP) as Pstrm; pose proof (dp_in _ _ _ HP) as Pin;
  pose proof (dp_za _ _ _ HP) as Pza; pose proof (dp_zf _ _ _ HP) as Pzf;
  let FRI := fresh "FRI" in pose proof frame_img as FRI.

Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, zsl_SIZE, DEFL_K6p in H.

Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P20 := fresh "P20" in
  pose proof HRG as (P8 & P2 & P9 & P20).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].
Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].

(* [comment removed for export] *)
Inductive dkind :=
  | KLastFlush | KStatus | KPending | KWrap
  | KPendingOut (off : Z)            (* [comment removed for export] *)
  | KPb (i c' : Z)                   (* [comment removed for export] *)
  | KAdler
  | KFrame.

(* [comment removed for export] *)
Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6p.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KLastFlush => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_last_flush m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStatus => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_status m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KWrap => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_wrap m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pending ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_out ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KAdler => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_adler m1 M1 X v a H1 ltac:(lia) ltac:(lia)) as H2 end
              | KFrame => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(unfold DEFL_K6p; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; unfold FR64; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.

(* [comment removed for export] *)
Ltac di_top HDI M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      di_top HDI M1;
      lazymatch goal with
      | H1 : DeflKit6p.DI _ _ _ _ _ _ _ _ _ M1 M1 ?X |- _ =>
          let H2 := fresh "HDT" in
          pose proof (DI_st_top _ _ _ _ _ _ _ _ _ _ _ HH M1 X a bs H1 ltac:(unfold FR64; lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          clear H1
      end
  | _ => let H := fresh "HDT" in pose proof HDI as H
  end.

(* [comment removed for export] *)
Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

(* [comment removed for export] *)
Ltac di_fwd_ms HDI Hms ks := lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_fwd HDI M ks end.
Ltac di_top_ms HDI Hms := lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_top HDI M end.

Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.
Ltac the_DI := lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.

(* [comment removed for export] *)
Ltac sc_cell Hsc lem C := pose proof (lem _ _ _ _ Hsc) as C.
Ltac zs_cell Zs lem C := pose proof (lem DPImg.psegs _ _ _ _ _ Zs) as C.

(* [comment removed for export] *)
Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition dstat_live (st : Z) : Prop := st = 42 \/ st = 113 \/ st = 666.

(* [comment removed for export] *)
Lemma mask_cell : forall m, rom_clear m AddrP.img_lo AddrP.a___init_ssp_1 -> cell DPImg.psegs m (0 + AddrP.a_deflate_1) 8 0x100400400011001.
Proof using .
  intros m HR. unfold cell.
  rewrite (rdn_ext DPImg.psegs 8 m (fun _ => None) (zw (0 + AddrP.a_deflate_1))); [| rewrite u_zw_small by lia; lia |].
  - etransitivity; [vm_compute; reflexivity|]. f_equal. apply bytes_eq_of_unsigned'. vm_compute. reflexivity.
  - intros x Hx. rewrite u_zw_small in Hx by lia. apply HR. lia.
Qed.

(* [comment removed for export] *)
Local Ltac agree_tower :=
  lazymatch goal with
  | |- agree_out ?F ?m (wbytes ?M (zw ?b) ?bs) =>
      apply agree_out_wbytes;
      [ agree_tower | lia
      | rewrite ?length_Z_to_le_bytes; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul]; lia
      | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul]; lia ]
  | |- agree_out ?F ?m ?m => apply agree_out_refl
  end.

Lemma pro_a : forall regs,
  dstat_live (ds_status ds) ->
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_deflate) : word) mem s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0x70)) : word) M s6p_rom)
    /\ DI M M ds /\ FRM M regs /\ rom_clear M AddrP.img_lo AddrP.a___init_ssp_1
    /\ getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 10 = zw strm /\ getr R 11 = zw flush
    /\ getr R 13 = zw (ds_status ds) /\ getr R 12 = zw (2 ^ 64 - 2) /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r [2; 8; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r)
    /\ agree_out [(sp - 64, 64)] mem M.
Proof using HH HP.
  ltac2:(KReplay.run1z (kr_t_Defl6_1p ()) [] "#67np%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>g003Lg004kS1?p,2dsO1O1g006KS1@Q1=g006eS1Af1g007lS1BQ!tN$8OS1C!t<$!ta$DO1S1Eg008mS1Fg009IS1GQ15Q1EO2dO3O2g009lS1Hg00;6S1Ip,1p!tw%JO3Q!t;$Q1Af2Q!t1$Q1CQ11!t+&KO1S1LQ1FQ!sz&L!sz&Q1Hp,5flushO1!sl/3!sl-!v0,M!si-M!si$S1N!sl&2sp!si14!si-3O1!sa-!s7%!sf&OO2p,2raO3g00<Bp,3ROMp,3memp,1Sp,1pp,2zp!v{$!t{'!sX$!tB$g00=VS1Pg00>kS1Qp,2HHO<g00@;S1R!suC2spQ1PQ1Q!sI'!s+%2dsO<S1Sf0Q1Sg00AJS1Tg00Aeg00BlS1U!v8'!s%%1!s+1!s%2!sM/!vh&VO1S1WO1S1XO1!s$,S1Y!s5/!s9%Z!t:7!s/%YO1S1[!sW3\!tk:!sO4]g00D9!v6=O6S1^!v[1g00EHS1_g00EeS1`!{Z&!t@$7O1O2S1a!vd/;S1bQ!vZ$GJ!wSXg00HYS1c!t7&g00J9S1d!s5,KWS1e!s5,M5S1f!}@'?S1gQ1TQ1@g00NSS1hg00O1S1i!u-+!s0'O3S1j!sR%Q!sM$PQS1k!sM+k!sM-l!sJ%Q!ut-`!sE-mO2S1nO2S1oO2S!vQ$R4S1qQ1>!s%$q!~u%RNS1rQ!#43%8!wW%sO1S1tpB1000S1uQ1u!vZ%S0S1vQ1Ug00T9S1wp,2fxf:!|p$<!x\-1!y51!s;81!zF/xO1S1y!y&/z!y;1!s;%{Q1FO3S1|!wZ+U@S1}O5Q!tZ'1!tZ:1!z>-!t%8~!t%%20f0Q1}O5S21O3!wN$!}sMf0f0!}k'22!vQ%VQS23f0f:O!s7&WiS24f0!|&1!s%8;!tj&25!t{226O1S27!|m:!~K2!sD+W!um5!s|18O3S29!z:'=Q1A!vm&!#6&$8O1S2:!vE&;!#6m%1S!z'$2<!s]9M!sU&=!sU$g00Y7S2>!vQ&C!uY$S2?O2S2@O1S2AO3S2B!sq9E!sq&CO2Q1JO3S2D!sO9L!sO&E!#9N3S2F!uT<1Q1VO1S2GO1!sf&HO2S2IQ1HQ!#<A,O3S2J!sk<WO1S2K!sf&L!tN$Q2>g00YTS2MQ1MQ!uc%NQ1MO2O1S2OO3S2P!sw<3!t\+Q!#:>'S2R!sV$6Q15O1S2S!#3]$Z1S2Tg00ZQS2Uf0g00[^S2VQ2SQ2=Q!s/&;!s/'L!s/'H!s/&!#<V/xO1S2W!tJ&!sG4y!s?&g00\>S2XQ2!xs$!s$,S2YO2g00\^S2ZO3S2[!#=h,f1O2S2\Q1Af<f1O2O3!#3n$i201rpB1120g00]>S2]Q2Vg00^KS2^Q1hQ1hO2S2_g00^kS2`!s9%Q2@Q2?O4Q2XQ2_O1S2!vA$b!}e%f0O3S2cO2!s$9i211MpB0121O2i221R!s3$2O2f0Q1bQ1p!w0$gQ1oQ!#67/!#5i%Q1vQ1U!#4''>Q!#4H&Q1}O5Q!#3I&!~j$Q!~e$>!~e$Q!|u%!|D%!{W%!{4%!z_%!yx%!y,%!x[%2SQ!vc+!vZ%@!vZ/!vU%Q!u_=!uZ'!uU/!uL%TQ1jQ1n!uUGB!uUEB!uUkD!uUd!uL%TQ1lQ1m!uUGF!uUEF!uUkH!uUdlQ1mg00_K!u9$ZQ1\Q1]Q!#A]2Q!#A</f=O<!#9{$`V!s]/!#:y3dsO8S2d!sR%agQ1U!sI/2dsO4S2e!sE%c7S2!#@w&!s8%dT!sW/p!sW+g!v&$!ts/3memO3S2h!s_%ecS2i!t8,g00f!sE$j!s_$i!#>3'h;S2k!#K>$Q1!~M$l!#@Z$iNS2m!w/$t!~^+1g00igS2nQ1sO1S2oO3O1Q!sM21O1Q!s@%S2p!#4>&31x!wa$3S2qO2S2rO2S2sO2S2tO2S2uO2S2vO2S2w!y,&dQ2w!z$GK!z$EK!z$kM!#6n$x!z'_!uO&TQ2eQ2v!uXGO!uXEO!uXkQ!|Zc!uL&TQ!{-,2u!u\GS!u\ES!u\kU!u\d!uS0TQ2gQ2t!u\GW!u\EW!u\kY!u\d!uL%TQ2hQ2s!uUG[!uUE[!uUk]!uUd!uL%TQ2jQ2r!uUG_!uUE_!uUka!uUd!uL%TQ2lQ2q!uUGc!uUEc!uUke!uUdlQ2qfVQ1g!#;6$jIS2y!#;r'g00kRS2z!#:w&!#Iu$g00l`S2{g00m?S2|!s8$m^S2}Q1hQ!#W6'O2S2~g00o6S30!s@331O7S3!u|%!t>/10NS33!t>'MQ2{!s%$|O1O1S34Q!t2&d!sp-5Q!t,&!s;/6O7S37!t,51ZS38!t,,!sx,e!sc-9!sx'!s;/:O7S3;!vD$12f!sz+Q!#bM&!#T,%1SQ!#Y[+6S3!#@l$147!#?g,2zp!sK-4S3=!sK%5F!sH93S3>!sH%6^!#[pW!sr-<S3?g0181!s7$!wZ,!v],!um,!s]-5S3@O2S3AO2S3BO2S3CO2S3DO2S3EO2S3F!|%Gh!|%Eh!|%kj!|%c32Q3!t<$37Q3E!uUGl!uUEl!uUkn!uUd!uL%TQ3;Q3D!uUGp!uUEp!uUkr!uUd!uL%TQ3<Q3C!uUGt!uUEt!uUkv!uUd!uL%TQ3=Q3B!uUGx!uUEx!uUkz!uUd!uL%TQ3>Q3A!uUG|!uUE|!uUk~!uUd!uL%TQ3?Q3@!uUFp+01A!uXD!sL$!u[jp+01C!u^d?!#:U$9AS3G!u2%O1Q1T!#:c-!s7$Q2]g01:V!#:p?!#:,,8!#:|-O3S3H!sk$!#T>%Q!#fN'PO2Q1PO3S3IQ2qO2S3JO2S3KO2S3L!wAME!wAHE!wAnG!wA`!s]%f0Q!w<-3L!w?53K!uzMI!uzHI!uznK!uzh!ui51TQ3HQ3J!urMM!urHM!urnO!xnj!u^$1TQ!{f$!ugMQ!ugHQ!ugnS!ugj!u^&f0!uc$!#zR%Q2~Q1_Q1M!#zs,2S3MO3S3N!sL,35!#{;/3O!sA-9!#{//3!uE$1@g01;fg01=:!#4K,1S3QQ3QO3S3R!sh+g01>YS3Sg01?6S3Tg01?VS3U!sA%@6!sf/O2S3VO1S3Wg01AW!t%1XO2S3YQ3YO3S3Z!#6^$C:S3[g01CVS3\Q!sI%]Q3[Q3WQ3WO2S3^O2S3_O2S3`O2S3aO2S3bO2S3c!y$JV!y$HV!y$nX!#9tcNQ3cQ1TQ3OQ3b!u^JZ!u^HZ!u^n\!u^d!uU%TQ3PQ3a!u^J^!u^H^!u^n`!u^d!uU%TQ3RQ3`!u^Jb!u^Hb!u^nd!u^d!uU%TQ3ZQ3_!u^Jf!u^Hf!u^nh!u^d!uU%TQ3]Q3^!u^Jj!u^Hj!u^nl!u^d]Q3^g01D4S3d!#:+&h!#]/-Q!#_I2!#^3&f0Q31O7i241z!sx$4frQ3MfEO6!sfHQ3M!sg$Q!tG%35!tG3!#_R-34f0Q36O7!t8&o!#;T+fB!t?2!s^1!sO,!sf$!t<'9!t<48!t<3:!t<+l!#<O+f?!t<3!#`A0!$93+3:O7g01DP!$@kR!#^b&2HHO!y5$1TQ3[Q1P!$BM$2Q3[!sN%!$/J$!$0]%1Q!$7x$S3eO1S3fO2S3gO2S3hO2S3i!sn,3\p,1SO2S3j!s5$S!#aO$C!$4p3!s+/KO1S3k!$4u53lO2Q!t7%mO2S3!$#'$Tg01EiS3oQ3\!xo+!u0$Q3S!y$,3M!sc&O2S3p!tq/!x3+!s[+!xD+!s[0q!s[18!s[3!wc+!#B@$!#A]'2!sj-r!sj0!#{q&!t|,!#|&,!s[,s!s[0!$Hf'2S3t!s^&!s:'!vy02W!vT%u!s,%vO2S3w!v^&xO2S3y!s~/g01FES3z!yD$!uM/!s8'Q3YO2S3{!te+|!sb/GQS3}!sb+S3~Q3o!se$!s;'!#h/%3Q!v-/40O2S41O2S4!s5$3O2S44O2S45O2S46O2S47!#4r$3iQ47!#5sH22!#5sF22!#5sl24!#5sc!uU%TQ3nQ46!u^J6!u^H6!u^n8!u^d!uU%TQ3pQ45!u^J:!u^H:!u^n<!u^d!uU%TQ3qQ44!u^J>!u^H>!u^n!$9bc!uU&TQ3rQ43!u^JB!u^HB!u^n!$9kc!uU&TQ3sQ42!u^JF!u^HF!u^n!$9tc!uU&TQ3yQ41!u^JJ!u^HJ!u^nL!u^d!uU%TQ3|Q40!u^JN!u^HN!u^nP!u^d|Q40g01H\!#DIc!#CV%!$N3%2S48Q3[!s6'Q1C!$aA$49O2S4:O2!~G&g!sa$!#y:$!w'HT!w'HT!w'nV!w'd!#{iRp+02X!u^HX!u^nZ!u^d!#{rRp+02\!u^H\!u^n^!u^d!#{{Rp+02`!u^H`!u^nb!u^d!#|+Rp+02d!u^Hd!u^nf!u^d!#|5Rp+02h!u^Hh!u^n!$0yd!#|>U2l!u^Hl!u^n!$1&d?!u[$!#w{/!ufK30!ufG30!ufm32!uf`!s]%f!#zcn34!uzH4!uzn6!uzh!#zce38!urH8!urn:!xnj!#zcX3<!ugH<!ugn>!ugj!u^&g01J2S4;!#F@]!$G#&!s%$34O1S4<O1S4=O1S4>O1S4?Q1Fg01KGS4@g01KcS4Ag01LNS4BQ4?!sa&4?O1S4CO1S4DO2Q3oQ1C!$mu$4EQ2:O2S4Fg01LfS4Gg01MKS4HQ1hQ4BQ3TQ3og01MjS4IQ4?Q4Eg01NLS4J!sH$EO2S4KQ4DQ2:Q!s:%!sw%LO<Q2Xg01NfS4MO1g01ORS4NQ!s3&P2S4OQ1h!s3%PS4P!s3+nS4Qg01QRS4R!s;'R=S4Sg01R\S4TQ4Tg01S<S4Ug01S\S4V!#|x$TGS4W!tf,Xg01TjS4YQ!s<%!th%ZO4g01UQS4[O7g01V1Q!t6&Q4UO2S4\g01VSf0f2Q4JQ2Tg01WES4]O2S4^Q1@!s9&ef0f2O2Q4]O3dg01XQQ1hQ3\f1O3O4S4_i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q4Ff0i287__arith!s<$8O4i297liafas!sO%9O>!$b[,1Y0S4!$n:%g01YMS4aQ2_Q4?g01YiQ1P!$dS%sp!z81O6S4bQ!$nu'3\Q3\O4S4cO4S4dO3g01[<S4e!sF&4dO3O3Q1=!~&$[!#f;'g01[YS4fQ1<f0O2S4g!yx%4gQ3wO2O2S4hf4f1f2f1!sG%iO2i2:2Hx!|I$:!s+$!t#$4hQ2p!}/$:!s+$3Q!|La4CQ1FQ4@Q4AQ4BQ4CQ!{e/xO1S4j!y&&kQ4GQ!{[1Q4I!sY$j!{=&4jO2!{N'!{C%!{1$Q!{9&Q!{4&Q!{/&Q4Q!ym,SQ!zs$Q4UQ!zi$!zN&!sy%YQ4ZO4Q4[O7Q4\Q4_!yF%!y:%!y1'kf0!x~'!xs4Q!xn'Q!xi&CQ4bQ!x7%lO3Q!x2,l!x21!#jD+!w|/{!w|%mf6f1Q4i!#59%!wn/m!wn2g01\C!wd3HPO4Q3o!#p\'g01]T!sK=!#m8,g01^h!sP9~g01`:!sB81!w{$3\g01aLS4n!#lE+4o!uQ$!s8'Q2NO2S4p!t7$b[!ssCcmS4q!ss-r!ss$q!ss1s!ss$e;g01fYS4!#oH&!%#A-!%%702G!#s'/4uO2S4vQ4uO2Q27!#o-$28Q4vO2!t%$g3!{pSp,2HFO:S4wQ24!y?&27Q28!~9$hJS4x!#;?%HQ1OO2S4y!$Bl$!#qg$!~0$Q4yO2S4z!y3&z!ud$O2Q!sa+I!$|u%2:!%9~+2:!%;L%S4{!sx6{O2S4|!sx&|!sx4J!%%:07O1S4}O1S4~!t0,4~!t0'50!t0550O2S51!t0%51!t04K!%#B/!t'$52O1S53!t0,53!t0+4!t064O2S55!t0&5!t04L!u:0!t0%6O1S57!t0-7!t0+8!t068O2S59!t0&9!t04M!%%V0DO1S5:O1S5;!t0-;!t0+<!t06<O2S5=!t0&=!t04N!wN1!t0$>O1S5?!t0-?!t0+@!t06@O2S5A!t0&A!t04O!u:1K!{o$5B!t,-B!t,+C!t,6CO2S5!#7w%5D!t,4P!t,,3kO1S5E!t$-!%D'&S5F!t$6FO2S5G!t$&G!t$4Q!u/-XO1S5H!t$-H!t$+I!t$6IO2S5J!t$&J!t$&g01iV!$b2Gp+02NO7g01jfS5K!$&B,!#|<,2?O2S5LQ4D!#5J+O5g01kn!t3LOO7Q!t-;!#4{'52!#4l%5MO2S5N!t@$q!t@/m=!t@LP!t@A3uO1S5OO2S5PQ4Dp,1S!t0$nL!#5h3dsp+03:O5!sv2!tB$3\O2S5QQ4D!#9g+5!$-q%5Q!s+$!s[,f0!sN1pB0124f0p,1Sg01o_S5R!tX$1O6!s^/!t8$!s`0g020@!tx:<!tx92:O2S5SQ4=!%7V,5g02!sO+4wO2!vR33!%E{72!%<461!%AU%!#:#/5T!s51UO2S5V!uC$C!%<v6!s%51!s2:!s%M!t4I!%?+2!s$uS5WO5Q4JQ1=!~X&YQ2=O2S5XO2!#PL%!s>'1NO2Q5XO3g0233S5Y!sC$!%N~&!s3$@Q1=f0Q1HQ3S!%84%2S5ZO1S5[O3i2;1b!yw$;g023!zI$!si$!sl'Q5Z!#E`%1=!#P{$Q1HO2!#Fa%1h!#Eg2g023nS5\Q!$=B$S5]!#EqGg024LS5!%:?$3O2S5_g024oS5`g025VS5a!sL%69S5b!|?$_!#Mu&!uG$cO3S5dQ!s-%e!#FWAi2<4__x1!uo$<!tB$@Q1hf0!#At$f0!s{&f!s-&gO3pB112<f0!vy&!#G<$i2=;!#M:%_de!#Mv$=O8!we&Z!w}$p+03VO6!x#0Z!x#&[!x#$6\S5h!#T^_|!$<j'!#K@-!s=,!#8H$!}[&3O!w^$i!#KB82|Q3\!x`&!#4d$j!t',!$>#%!x~&!sr,k!#K_h!t>%lQ!#S@'!t1-m!#KrB5i!#Kr2!v'1!u:&2{Q4DO1S5n!#NR+!uJ$~O2S5o!v3:!uw25kQ5nQ4~!#Nb&!sb$p!u{c5m!up,!sy%q!ukDo!#N_3@g0281S5r!#NU%2|g029>!#T@?5s!#Nv$5t!s['!ug&!s?&O2Q!z`d4?!z[34?!zV+4EO2S5u!zQ?5j!#[N$Q4K!w/d!yy%X!v|Du!yi@4?Q!y\'4E!wx&v!#U$9!u0&!yM&!yBe4XQ4YQ!y7Fv!y75Q5rQ!xX+4?!xS-4t!#5_$!#>9+!#=m%5>!#:8$wO3S5x!sN;1Q!$A6%5yO3S5z!ss:!$ET+1Q5:!#;A0{O3S5|O2S5}!#f0I!#yAG3!#yAm3!#yA`p+03\Q5xQ5Y!zJ$w!vA$!uaH!$VV6S5~!ud5bO2S60!ugE!uO&IQ1Hf2O1O3S61!uyH!$Vn>S6!u|GB0124!#G$%!y7-!#G//Q5SQ4=f0!#G%&S63f7Q5wf0!#Fw0!sN%Q5wO5g02:XS64g02;9S65g02<GS66!sR+g02=SS67!y'$g02>]Q1hQ2VQ1h!#F~$!|m$2@!s9'!$1$%!s=%!#L[+!};%!#Zz+!s6%!#Z=+X!}o$!%T|/68g02?:S69O3S6:g02@GS6;g02APS6<O4S6=O3S6>g02BZS6?Q2Zg02ChS6@g02DZS6A!#ka/!s%e5nO1S6BO1S6CO1S6DO1S6EO1S6FO1S6GO1S6HO1S6IO1S6JO1S6KO1S6LO1S6MO1S6NO1S6OO1S6PO1S6QO1S6RO1S6SO1S6TO1S6UO1S6VO1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\g02EhS6]Q3\O1O4S6^Q2VQ!x,$G6S6_Q6\Q2?Q4DQ!uz%!s]%`O1S6aO4S6b!sU%Q!vS$Q6@Q6aQ!st-c!sE'!so$5M!so-!sj$dO1S6eO4S6f!so4e!so/g!te+HDS6hg02IRS6i!s|$O!#QY,:O1S6jO1O1S6kO3S6lQ6iQ6AQ!up%mQ3\Q2?O3S6nO2S6o!tn1O!tn&!vJ%pO4S6q!tf4p!tf/r!sE'h!t6$p!t-$KO3S6sQ!t1%t!t1-!sE$4DQ6\O4S6u!t%/g02J^Q6\!sB&v!s\02:Q4=Q6]Q5wO1S6wO4S6x!sd,4]g02KPS6y!sJ$!y+$zQ6]!#O&31!s%~!s%h3eO1!s$~!s$2S6{!s51|O4S6}!x`4w!vu${O1S6~O4S70!wA/!sH'wO4S71Q2XQ65O1O3S72O3S73O3S74O3S75O3S76O3S77O3S78O3S79O3S7:O3S7;O3S7<O3S7=O3S7>O3S7?!#OS;Q!#OD+g02LBS7@!#@B8!#BlD5_!#@Y%S7AQ2nQ4T!sz%fS7B!szV_Q5`Q5l!sz&O6S7CO8!#A\:!#Om$S7DQ1h!#Eg$f0O2S7E!#O}%1Q3\O3g02MJS7F!#;;$S7G!#;D,<S7Hf0!#8n'fOO2!#BT$!s+$=!%Xv&hg02MgS7IQ6=Q6\O2S7JQ!s4&!~'&2S7KO3O1eQ!#:S,!sG$^O4eQ64!x`$>Q6bQ7>g02O1S7L!#;P,!#_g0!s0,f=!#?W%!sB,!#RU&!sK-0O3!#<Y%7M!xdG!wLH_!#E{A!wE'N!t`+f0!tX%!vx%Of0!#b1,1!vw/S7Pg02PAS7Q!#<|-!$dn$_Q2:Q3T!#OV$7RO2O2S7SO2S7Tg02PaS7U!s[-7S!ugH!{H9g02QDS7V!v'87A!vED4Yg02QhS7!#Oc$!#R[$MO2S7XQ1!}E$Y!|,+ZO7!|/'Q!t@:!|~Bg02RKS7[!}'/\Q7ZO7S7]!|5E!#ZC$TQ7EQ3of0!#t:$7!%R]%3[!$#r$2S7`Q3of!#oo&S7a!|>1b!xD/fM!|?1O3O6O8Q1qQ4N!%bO$7cQ7c!#F2&rQ7cO1S7dg02S2S7e!#fn,HQ3S!|b$7p+03aQ6:Q6;Q6<O4S7f!}'&gQ2?O2O1Q4DO4g02T8S7hQ7c!~U%iO3!}d+TZS7jf0O1Q7IQ7fQ6aO2O3O2i2>2bs!v0$>O2!}c5b!}c1cQ7=!yu%p-0!yxX!xY;7Ag02UW!sB7f3O6S7kO7S7l!yH,!#5^Ci2?4__p!#^[$?S7m!u%&!x`$!xH%nQ!#5T0!s+$?S7of0Q4p!xE03!#5^7!#5K&aO2Q!#5F:c!va1fQ7<Q!#5A/!#lh0!s0,f<!#5A&q!#5A4q!#5A5p!~X&7NQ!#3s$q!#3s9qQ7Q!s|-!#3S$rQ7U!s;0!st'^Q!{K%!tA+L!{K;!{C/7dQ!{66gQ5M!zp+Q!za,Q!z\1e!z\%!zV=f!vs1gQ7;!t}'mQ!x-%s!u$0!x-Ae!x->g!t91oQ7:!w^&2!wQ%!$p_36kO2S7sf0!$#o$5ZQ5P!#PK'4S7t!#7H+!#hG7V;Q1hQ!#hJ$2O2f!#YJ'O4S7u!#7iDVYS7v!#6OUa!s+$!#hd$!#5s$!&;k%2S7w!#`_&uO2S7xO3S7yQ7xO3Q!#6~0z!t2H!#ij&3vO2O3S7{Q7[Q7y!#@u&!#8g,!u>]!t2'6k!t2%|!tx$!uT$7w!#k#$7}!#=i'!swE7}!s[&~!so$!t315OO2S80O3S81!u<+!#4PD@4__x!y-%@S82!w:$!yh-2>f1!w8%83!s-&4f0O2S85!sH%f0!va$S86Q83O2!#^9$!s@%!zE&87Q2>f2!#lo$88O!$wI&88!s9&9!sS%!u7%:O!$B&'!#5h,@S8;!#mH%!#DI+5!|a2!#qL$3\O2S8<Q5RQ2@O1S8=O6!uF,7J!tc$!#:x&=Q6mO2S8>!s]&?!tl,>!tl&@!s]&5O!#Yv$!}U5o!}U1qQ79!#6]0!#{7&p,1Sf;!}q%!#|/$!#6K%!s?$!#6E+8A!#6E0!#zA$!#6?/8BQ7Q!sj$7SO2S8CQ7U!s5&!#B[]!#;a;\!|bQl!{V$8D!|b$!s9$7XQ10!#Ot$3S8E!}c'8F!|x/!#AhD8G!vR$!#AS&!zG$H!zG,lO2S8I!$~k$8JO2Q!#Aa18K!vk%p+01]!#99_O!#99EpO2S8L!#9<@q!yR1rQ78!xj'DQ7H!t}%fP!#Ls9!{&'!t8$M!#96;r!t31tQ77!#967!#`E$KO2S8N!#91-Q!#91,8O!z~1!sb%8NQ2@!sW'f0!sV/P!#9a>Q!#9CC!#6~:!#85B!z;&!#7wx2K!{G%Q!t2$!#7iH!#7[%_!#7BK!#7:&RQ!#7:'!#6s$8I!#6i5!w}%SQ!#6_&89f1!#6I:T!#6I%!yr$6!#6D15QQ!$/;,8<Q!#6?08M!t9$Q!#6%&!#5v$8MQ3\!#5v:t!z=1uQ76!#5Z1!}'Bf1!|z=!$0q'!|u-!z9'U!#7,-p!$1J1!#9>+9!{s&!s@,!#Fb&!sI+!#7B,V!#Fa1!tO+!#7G1WQ7Q!sy,!#7L$XQ7U!s:/!#7Q~!#7Q9!#@w$!#7$,Y!#7$QZ!v7$TQ!#6v$86!#6l%[!#6l5\!v=-p!%[e$!#6q5!z/1!#7#F8L!z+%!#7#<g!#6t@u!zP1vQ75!$&i&!x<'2S8]!s{'JQ7JO3!sm5v!sm1xQ74!#>70!#p[%Q5wf0!#tT0!t#$5w!yo,!xy&!$+&e5wO2S8^Q5`Q8^!#ztB!tW'Q5wO3!#{#&!s+$9Q7QQ5w!#[I3=!%=r$S8_O2Q7UQ5wQ8_!u4J!#Y[X!zo$^!#6cG8^Q4Y!#?Y/1:!#?Y$`!#8W+!v&<!$C2&5w!$C#%w!%D/,:O1S8aO2S8bO2O2!vJ1!#>|M8LQ2:!z{%=!#>|>w!#Q7Bx!z<1}Q73Q4Jg02W=g02WcO2S8cQ3o!#>c&zO2!s1'|!#7O8}!sx070Q72!xGK!#h$U!za%!zr&{O2S8d!#h3'!znF{O3Q!#gi&!zw2!#AU2!{w$e!s4'~!vw$!#A]470!uu1!#li'!~y&!y+$!s~%8eQ8e!~p671O4eg02XIS8f!sn%O2O6!s$?g02XjS8g!sn0!#nL%^Q7?O3O4S8heQ8hg02Z7S8i!sB$!tG-7f!&R2$65!u'$!s/%!#o9'!#od'!#sf'!#t9'!#t^'!#u%'!#uT'!#u|'!#vO'!#wW%Q!#x#+!#xZ'!#y&'^!#p<+!s$7S8j!s1,kf0O4Q!uo/7fQ8kO4S8leQ8lg02[KS8!x9%!$=E&bQ2CO2S8nQ!&kc$T!sD3EO2S8o!&Xu28p!sQ6=O2S8qQ5[O3S8rQ4@O2S8s!$,,$`Q8mQ8pQ8sp+03_!s4$rQ4@f7Q1FO4O4!$[i$!sx%8nQ1H!#dW+b!#dW-8t!#dW$8uO1!u#/!tr$Q7IQ8tQ6AQ6ZO1S8vO2!sL2q!sL+g02[fQ6mQ6]Q2?!#:?$w!sV&4@!#BY$S8xeQ8xeg02]4S8yQ8t!ub&VQ2^!#e]$^BS8zO2S8{!$fy%8zQ1EQ6\O4Q2VQ!s=0LQ8v!s=6MQ8w!&WF$8{!xY'S8|O3S8}eQ8}Q8mQ1TQ3jQ3op!%RX6!s%~!s%H26O1!s$~1S8~O1S90O2S91O2S92!xA$!#9U&2@O2S93Q3oQ2@Q!sM%4O2S95!sM&48!vX$!$/W%4EO2S96O2S97!sn'tQ3o!#Dw+!si%8O2S99!t80!$d3-9:Q!$d3/!w[%8~!u#$9;O2S9<O2S9=!sh1!$d$,9>Q!$d$/!s[%?O2S9@!|M%9AO2S9BO2S9CO2S9DO2S9EQ8mQ3jQ91!#k~y\Q7kO7S9F!#FF+\!#MsG?S9G!#kY+8Hf!u\$HQ7`!#kY59If0Q3m!#V=&`!#MM1!uQykQ8FO7S9J!uQ+!#uVD!#<A%!y'%K!#I^&9L!v1KM!v1+f1Q8JO2S9N!#t-$!sy%O!v;7Pf0Q3j!v;:O4Q8mQ95Q9D!s/$3Q94!vOy!#Li@x!#gP09Q!yO&R!v|Jl!sf$!#@4&S9S!vqKT!y|,3[Q4uf!vg$U!z-%V!~u'>f!$`J%9WO2S9X!w-7Yf0Q3h!#Tl$+01d!zD~!zD/!z4C!#Pa/9ZO7S9[!vsJdQ4YQ!zf+!vpK\!zc/3[f0!#Q=$9]O2S9^Q3oQ9W!zn$!vc7_f0!wN%!$VA$2S9`!vp;!zy&7Q9CQ8mQ48Q96!#G:%9GQ!~r$4:!$N0'+01F!wX~!wXR!#p=%9O2!#^C4!#3MFX!wZRa!wZ4!tJ$2!#3C$4E!wS9bf0Q48!va>!wI&9Q9BQ8mQ3tQ98!wI23x!#Vf/L!#7B~!#7B-YO7S9c!vs+!#6bLd!#6b/[O2S9eQ!#6X8ff0Q3t!uV?!v?&=Q9A!s/$:Q9<!ujcl!#<:Ug!t=&7n!#<09h!$$c2P!wo~!wo/!$1`/!#<0L;!|H,!uyJi!xF/7_!{b'9;!{b9jf0Q4o!v/=!xH&@Q4@!s/$>Q9!$>A&9gQ!vn%!$#K-O!vn7Q9iQ!t8%r!sQ=O4!#LG'!#LM,!#D4%g02_PS9k!#LO%c!#LO-9lQ6XO2S9m!#Y&$9mQ90O!%m{%!#Du'9kQ9lQ6YO2S9!$ZG%9n!sO>ZO2S9o!sO&oQ4E!sO;!|I$p!sO&p!sx>`O2S9q!sO&q!xJ%!sO8dO2S9r!sO&r!sO'!#My&!#N#%9seQ9seg02`ZS9tQ9l!#Mz%4HQ1hO2S9uQ2`!$\m%6XQ90O4S9vQ2VQ!s@0Y!s@&w!s@4ZQ4EO4S9x!s@4[!sZ&y!s@4`Q9;O4S9z!s@4d!s@&{Q2XQ9uO1S9|!#TH/9}O2S9~eQ9~!yL%eQ4@eS:0g02aiS:1!xj&d!xj/:2Q9|O2S:3eQ:3Q8mg02c8S:4!#Ws,!s\$e!s\05Q2`g02dFS:6Q2TQ6lQ2ZO4S:7O4S:8Q1TQ!si/!sV$Q!sQ&n!sQ&9O4S::!sQ@s!sQ&;O4S:<!sQ@iQ6mQ5O!$Oo$:=Q4]O4S:>O4S:?!s_E!#R=%XO1O1S:@Q5OO3S:A!sl&BO4S:C!slH6jO1S:DQ:@O3S:E!sg&FO4S:G!sgE8aQ:DO3S:H!s_&IO4S:J!uoFHQ8aO3S:K!s_&LO4S:M!uoI9O1S:NQ5HO3S:O!sg&PO4S:Q!sgE2:Q:NO3S:R!s_&SO4S:T!s_E3\Q2:O3S:U!s_&VO4S:W!#Q<$:XO2S:YO2S:ZO2S:[O2S:\O2S:]O2S:^O2S:_O2S:`O2Q8m!#fs&PO2S:aQ3[Q7s!$B$$:b!#:0a!#QI,!#iZF1!#9dP:c!tg&9!$%9$\Q8:!#9^7:d!#AZ4!w=$e!#<lm!#A>,!#ND@|Q7[Q!$Gl'!ubKf!ub'eQ3[Q87!wh$!ub7g!#Af4!ub$h!#;52!#8F&!$2%$:5!#`7$:i!$1`%!sD$SQ:i!$2O$!$Gb$eg02eRS:j!sV$lO2eQ2Tp-0Q4e!z^&:7O3S:kg02f]S:l!{'04`!sK0mO4Q!sp%:mO2n010!s#$20101eQ:8eQ8mQ::Q:`!$'4/!#vz'5Z!ze&n!#{9':o!#Sg%:n!#>;&TQ!#PC2fO3S:p!v,/S:q!xlc!#OUJe!xl0S:r!xoKs!xo'^!w`&9W!#S4$:t!u}&u!x}7vf0Q!#OE,!ur$w!xy2!$$s&!y%6mO2S:x!$8+$:yO2S:z!y/'x!tM$!tJ&{O2e!x;&6n!y,79O3S:|Q!y$<!sF$}!y$,}!y$6:!y$%<Q:_!$%w1!#|}'N!t^&~!y%+;0!#_f%:~!#ML2!#]c'b!#D;0S;!#`9b!#]GJ!$/h%!~kR;2!xz'N!uk$S!~k;;3!#],/bO3S;4!xk2!$#e1!xq5pO2S;5!$-^%!xk&;5!$/+$!~t&!xh's!xh7;O3S;6!xh=!sF$7!xh+;7!xh6<!xh%?Q:^Q!#j|%!tt'2@!$A0$;8O2Q:nO2S;9!sG&!#@`$2S;:Q!%Vs%2ggS;;!tW,1HQ;8O1S;<!$&%$4]O3S;=O2S;>!yD&!#NIn9QQ9ZO7S;?!#Pm+!#~Q[!$6R%dQ80O3S;@!#3Y&;AQ:r!ybES;B!|I&9UQ9]O2S;C!vw09W!vw&DO2S;EQ:u!yz1S;F!$5^&!&M2$S;G!yr/Q8mQ;:Q;!#NE&!$'a_80!ui$c!u[&!#{f;;:!#{R0S;Hg02hgS;I!xd,;8Q4D!~@c!#dc+;A!}nKJ!}n'VQ;E!}f7KQ!#:70!#:4~!#:4-!ya$;@Q4ZO3S;L!#4CWM!#:?2;DQ2:!#3'%!uc7NQ!#:$0!y>&4Ag02j<S;OQ2!%1s%!%\e$[!%4d'2:O2S;P!%-`+;OQ3TQ3[g02jV!s]+!%5;,!%\fj5mQ7[!%\^E;P!%-l2S;QQ!%\#';8Q4gO2S;RQ!%[{%SQ;8Q7RO2S;SO2O2S;Tp!&7@$g02k8S;U!sa-fQ1<f1O2S;VO2S;WQ3oQ;VQ;SO2S;!&+j%!s<+!t%%2:!#Ti%;Yg02k_S;ZQ;WQ;X!sO31hf0!xA$3Q2:O1S;[O2S;\O2g02lHS;]Q;WO1Q4!$Jh$hQ3o!sY/!s4$!wX$]Q3o!%c8$O1i2A1y!sH$A!sN%S;^!u#$V!$,2%!u>%_Q;SQ;\g02lfS;!%_z&!s%/3S!t;/!s19!sJ$Q1h!t%%g02mL!s7%g02moQ3S!td&4O2i2B1m!s]$Bi2C1n!s1$CS;aQ;8!w/$!tk%8O2Q7RQ;[g02nS!z1&!t_&TQ3T!tW:4H!%?d&Tf0O!%,I&3!zJ-S;bOBO<O6f0O4Q!w`$o8Q3VO1S;c!#70&WO2S;dg02o]S;eQ1MQ3fO2S;fQ!%A@%MO2S;g!sU'fO!%:%&3g!}--000S;h!sK&!sY%iQ4@g030ES;j!s}%f1O3pB0000i2D2Ha!u#$DS;kQ!sS$!t1'!s~/!sF$lQ!tg%!#<\$mQ!t\+2!%;_+!~d0!t\$n!s|&!tL%2?!tL,!tF'o!tF0!#3N1DS;p!wL&!~13!$M+E!#<eU;@Q7[Q7w!~Z+!#OM?wQ4YQ;L!#n94!#>0W!%JG&7xO3S;q!tWT!#80%q!sg&r!te+S;s!#8/G!$Q7&!#>`%SQ5f!#>]%tf1!#ff&3SQ;t!#7D%u!#b?&3[Q83f!#on%2Q84!#45$v!#8a3@f0!#51%8O2p,2spf6O3S;!#8s%i2E7__sat7!#H{$Ei2F!s7&!#6a$Fi2G!s7&!u<%Gi2H!s7&!uG%Hi2I4cstr!s4$Ii2J3Hx!#7N$JS;x!}X&!%kp%O8!#g-2!#Le%!um%yO2Q:{!#6j%!#E7%Q!#E22yO1g030iS;zQ2>Q2?!$XH%S;{!#ED%!#Gf%!#GC0:=O4!#Go4>O3S;!#MY=!sF$!#MY+;!#MY6?!#Go$CQ:]!#Go5:@O2S;~!#<[$;8!$v/&<0!sO&!#`k$2S<1!uf:~O1S<2!#Gr,<3O2S<4!#Gr^!#GSp!#oA$!u_$<5O3S<6!#G^&<7!~]H!#AM'!#H0D<8!s^$!#G}3!tL%9O2S<:!w0$!%eS&!#H,/<;Q!#Gw4<1Q<3!#Gwf<5Q7[Q80!#@WB<1!#Gw1<<Q!#Gr/~!#Gro<!#EEJ<=!#Gr+<:!#E55<>!#Gr~!#GrB<6!#Gr$<?!#GrV<@!#Gr2<9!#Gr?<A!#Gr2!#ED/~!#ED$<B!#ED,~!#ED$<C!~A%D!#ED%Q!#E?+~!#Bu$<E!#DN%<CO2S<!&Vv%!s<+!sr%!#E5'<GQ;ZQ<EQ<F!sJ3;[O2S<HO2Q;]Q<EO!#Ds>!#DN';_Q<CQ<HQ!#D>^;a!tN$!%X4&;~!#CW&Q!#B_/<GQ;cQ;dQ;fQ;hQ;kQ;lQ;mQ;nQ;oQ!#?T~!#?T5<6!#={S<?!#?T4!#=u]!#4U$I!#=u/<I!#=u$<JO2O2Q!#=\6Q;!zH/E!s+$F!s+$!#4|$H!s+$I!s+$JS<K!#<dI!t\%L!#::%y!#60%!zI$!#:+9<LO1Q!#<g$5O!sf$O1S<M!#<g?A!#<g6BO3S<N!#<g<!sF$O!#<g'<O!#<g5C!#<g$GQ:\!#<g6DO2S<P!uS&~!#<g'Q!#<g&D!uv&R!ua:PO1S<S!#<g-TO2S<U!#<g~!#<gW!u_$VO3S<W!#<g'X!{pH!#<gNYQ!#<g8!tL$ZO2S<[Q3[Q<9!#<g7\!#<g6RQ<T!#<ggVQ7[Q<5!#<gCR!#<g2]!#<g/<P!#<gpX!#::J^!#<g,[!#:&6_!#<g~!#<gCW!#<g%`!#<gWa!#<g3Z!#<g@b!#<g><P!#<g%c!#<g+<P!#<g%d!~A%e!#<g3<P!#<g%f!#<g&dO2S<g!#5D%f!#<C+<P!#<g,hQ;ZQ<fQ<g!sJ3!#<g$i!#<g%fO!#<gKdQ<i!#<gb<P!u}$J!wc$P!#<g9h!#<g~!#<gRW!#<gT`!#<gpDO2S<j!#<g0!&A`%<k!#<gjl!#<gJ!t\$m!#::$<L!#<g-!#:+:m!#<g':!#:z$O1S<n!#<g?E!#<g6FO3S<o!#<g<!sF$p!#<g+p!#<g5G!#<g$JQ:[!#<g58aO2S<q!uS&P!#<g'r!sO&!$2s$2S<s!ua:qO1S<t!#<g-uO2S<v!#<g~!#<gV!u_%wO3S<x!#<g'y!{pH!#<gNzQ!#<g7!tL%{O2S<|!w0$Z!#<g7}!#<g6sQ<u!#<ggwQ7[Q<V!#<gCs!#<g2~!#<g0q!#<gpy!#::I=0!#<g,|!#:&5=1!#<g~!#<gCx!#<g$=2!#<gV=3!#<g3{!#<g?=4!#<g?q!#<g$=5!#<g,q!#<g$=6!~A$=7!#<g4q!#<g$=8!#<,%=6O2S=9!#5D$!s<+!sr%!#<g'=:Q;ZQ=8Q=9!sJ3;[O2S=;!#<g$=8O!#<gJ=6Q=;!#<gcq!u}$!#<g$q!#<g8=:!#<g~!#<gRx!#<gS=2!#<go8aO2S=<!#<g/=<!#<g$==!#<gi=>!#<gI!t\%!%86%<m!#<g-!#:+9=?!#<g+D!sf$O1S=@!#<g?H!#<g6IO3S=A!#<g<!sF$B!#<g'=B!#<g5J!#<g$MQ:Z!$1&6HO2S=C!uS&q!#<g&=!&|/$[!$G{%2S=E!ua:CO1S=F!#<g,=GO2S=H!#<g~!#<gV!u_%!vO$J!#<g&=K!{pH!#<gM=LQ!#<g7!tL%MO2S=N!w0${!#<g6=O!#<g5=EQ=G!#<gf=IQ7[Q<w!#<gB=E!#<g1=P!#<g/=C!#<go=K!#::JQ!#<g+=N!#:&6R!#<g~!#<gB=J!#<g%S!#<gWT!#<g2=M!#<g@U!#<g>=C!#<g%V!#<g+=C!#<g%W!~A%X!#<g3=C!#<g%Y!#<g&WO2S=!'ff%!s<+!sr%!#<g+[Q;ZQ=YQ=Z!sJ3!#<g$\!#<g%YO!#<gKWQ=\!#<gb=C!u}$J!wc$C!#<g9[!#<g~!#<gQ=J!#<gTS!#<go!#4U$]!#<g0]!#<g%^!#<gj_!#}wJ!t\$`!#::$=?!#<g,!#:+;`!#<g'8a!sf$O1S=a!#<g?K!#<g6LO3S=b!#<g<!sF$c!#<g+c!#<g5M!#<g$QQ:Y!#h96NO2S=d!uS&C!#<g'e!sO&!$\{$2S=f!ua:dO1S=g!#<g-hO2S=i!#h9~!#h9W!u_$jO3S=k!#<g'l!{pH!#<gNmQ!#h98!tL$nO2S=o!w0$M!#<g7p!#<g6fQ=h!#<ggjQ7[Q=I!#<gCf!#<g2q!#<g0d!#<gpl!#::Jr!#<g,o!#:&6s!#<g~!#<gCk!#<g%t!#<gWu!#<g3n!#<g@v!#<g?d!#<g%w!#<g,d!#<g%x!~A%y!#<g4d!#<g%z!#<g&xO2S=!$4E%!s<+!sr%!#<g+|Q;ZQ=zQ={!sJ3!#<g$}!#<g%zO!#<gKxQ=}!#<gcd!u}$!#<g$d!#<g9|!#<g~!#<gRk!#<gTt!#<go!#4U$~!#<g0!$'U$S>0!#<gi>1!#h9JNO2S>!$[m%=`!#<g-!#:+9>2!#}z+H!sf$O1S>3!#<g?O!#<g6PO3S>4!#<g<!sF$5!#<g'>5!#<g5Q!#<g$TQ:X!#<g5!vr%6!uS&d!#<g&>!%XG&!$r'$2S>8!ua:6O1S>9!#<g,>!sx$;!#<g~!#<gQZO3S><!#<\&>=!{eH!#<\M>>Q!#<\7!vz%?O2S>@!v}$n!#<\6>A!#<\5>8Q>:!#<\f4ZQ7[Q=j!#<\B>8!#<\1>B!#<\/>6!#<\o>=!#:/I>C!#<\+>@!#9w5>D!#<\~!#<\B><!yu&E!#<\V>F!#<\2>?!#<\?>G!#<\>>6!#<\$>H!#<\+>6!#<\$>I!~6%J!#<\3>6!#<\$>K!#;z%>IO2S>L!#59$!s<+!sr%!#<\'>MQ;ZQ>KQ>L!sJ3;[O2S>N!#<\$>KO!#<\J>IQ>N!#<\b>6!u}$J!wc$6!#<\8>M!#<\~!#<\Q><!#<\S>E!#<\o!#4U$O!#<\/>O!s=&P!#<\jQ!#<\I!tE%R!#:/$>2!#<\,!#9y;R!#h-+N!z`%1S>S!#<\?R!#<\6SO3S>T!#<\<!sF$U!#<\+U!#<\5T!#<\$WQ4@!$}v2!$wv'>6!uL$S>V!$VJ'!%-y$2S>W!uZ8f0!uY+2:!%u=%S>X!uY-!vt$4S>!#Sc&93Q>!~4$Z!vY$!s}72A!#=L-!}k$\!#=L~UQ9S!{rH!%#-'>]!#<lF^Q!#<l'9X!v~$!#Xk$S>_!#<Y2`!#<Y6WQ>[!#<Yf!#?]$!$jdD>W!#<Y2a!#<Y/2@Q4DQ!%'Cn>]!#:/Jb!#:/+>_!#9w6c!#9w>2@!#9w%d!#9w+2@!#9w%e!#9-$f!#9w32@!#9w%g!#9w&eO2S>!'gt%!s<,!#{h$>iQ;ZQ>gQ>h!sB,!t6%!#9o$j!#9o%gO!#9oKeQ>j!#9ob2@!uu$J!~Q%!#9o9i!#9o~!#9oQ5d!#9oT<!#9oi5f!#9d+>O!#9Yjk!#9Y7!%1~,1TQ!%1`$>R!#9N-!#6r8Q:yO1Q!#6c/!#9>4U!#9>6VO3S>l!#9><!sF$!%86+>!%866We!%N91!s$,g031IS>n!t+0!%K/$!t/$O2S>oQ:7Q2VQ>oQ:9!s/';!s/'>!s/'B!s/'F!s/'I!s/'L!s/'P!s/'S!s/'VQ2XQ>o!%ww4S>p!s/'qO4S>reQ>rg032XS>sp,2fxQ1Ug033jS>t!&u=+6dO1S>!'$%$>v!uA$TQ2Z!s/N4]!s87XQ2TO1O3S>w!tv3xQ2VQ1rQ8zO1Q7hQ8zQ6aO2S>y!s?6eO2S>z!s?6pO2S>{!s?6\O2S>|!s?6wO2Q2X!s<'O1S>}!te/~Q8|Q9}Q>qp+03fQ68Q69!%M:$Q1{!'#E-g035=S?0Q6]Q1~O1S?1Q2V!t2$A!'5`%!s4+!,-k'?2!s<'m!sE,4<O1S?3!s7-=O1S?4!s7->O1S?5!s7-?O1S?6!s7-CO1S?7!s7'p!s@,5nO1S?8!s7'\!s/&8v!s8']g036LQ1!,i-'?9O1S?:!sF'w!s/4z!t+,6H!u_/6I!s40JO1S?;!s7-KO1S?<!s7-LO1S?=!s7-MO1S?>!s7-NO1S??!s7-O!t10P!s40Q!s40R!s40S!s40T!s40U!s40V!s40W!'$<$!yD$3!s$AS?@O3S?A!sLCBQ2Vg036jS?Cg0386S?D!%MU%4DQ??!%}s$?CQ!s=%2:!s=$>!s=2:N!s=$=!s=25H!s=$<!s=28a!s=$;!sk3D!s=$8!s=3@Q!&|P$4DO1!t/3O!sY$2!&#R$?C!#445?EQ>uQ!%X<$!%YU'!%YD'!%Y3'!%Xz'!%Xi'9{Q!%Xr12|Q9!u'&!s=0!%0Z%!sB734!s=84<!s=9=!s=9>!s=9?!s=9C!s=9D!s=85n!s=86B!s=9!t&96!t&96E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=%!%`u0!s$cS?FQ2VQ:6Q6l!s/'n!s/'s!s/&:=!s/'A!s/'E!s/'H!s/'K!s/'O!s/'R!s/'UQ2XQ:6!~L7G!s/'!,e{$^!sV$6O2S?IQ!%[h$!tW%6n!v0%!s=0l!s=&XQ?I!t'%S?JQ?G!sq&!s%%8zQ1hO2S?KQ4HO2S?LQ8zO2S?MQ2`Q!s4$!s/$KQ4HQ2`!sV%!'0`$O4Q4=O4S?NQ6w!tN&!s\C3\O4!#TI$!&6?&!sYB\Q5O!sY+p!sYKM!sY+e!sYJ2?!sY+a!vS&M!wX,S?OO3O9S?PQ8kQ4JQ2^g039BS?QQ4N!&=X$2S?R!t&$!s9+Q!sU$O4S?SO2Q1@Q?Rg03:QS?TQ1UQ>tQ>vQ4]Q>xQ>~g03;XS?UQ1{!#A`%3U!tj$8O2S?VQ>qO5S?WQ!&>o&8Q?SO3dQ4^g03<jS?XQ16!&U8$6f1O1Q1!&;[$6f2O1f1f0!&G]'4ff!%1U$!s/$1O2O3S?Y!#Ki$!sI,2f1!sI%2f0O2!sc&6f3O1!sA$!'Aw%S?ZQ?Y!sB&4O1!t$$!sB&g03=H!'zd%3f0n20!#J$&12!s-%0i2K2b!#LH$Ki2L2b!&xI$L!s+$CS?[Q!uM4?ZpB112K!s+$L!s+$CS?\f0Q1<Q1|Q1HQ1{O1S?]!&QX&{O!&E]&!'gz$1|!uO$Q1<Q?]O2O3dO4i2M1!#N1$MS?^f4f3!u/&L!'F_,Tg03=lS?_!%lT%g!%lT-?`g03?7S?aQ?PO1S?b!w9%TQ2S!#NC%!,qL$3@AS?cg03AOQ8|g03B]O2S?dQ?bO2O2Q2ZO3S?eQ!&B\&!wP%S?f!&Bh%if!'F?4!ti$CfS?!&DL,?`Q?PO4!'HZ4g!'HZ1!sA&!'_P$7IQ!u@$E0S?h!u@&iO2O1g03F8S?jQ?`!sc%g03GES?k!sK&lO3!su$!#P]$!#Qe%2O!+XR-TQ!vY+h!vY0mQ!vL0!us+!uj+!+A%61TQ!ue0m!ue:h!ueCmQ!uX%Q?jQ?!,O%&!uF:!'L]I!+vu1S?n!'OC9!+vxG1!'LZ+!'@N$?oO3S?pQ!'L^Fl!yT%qO!+B#]!x'2j!x'0r!x'=?qO3S?s!w}@r!w}/?n!we5r!we/r!we;!to0k!to0tQ?bf1!to5!vA+m!ytFt!yt:k!yt:1!u5't!u5/t!u59!ylJn!yl3u!yl:n!ylG!yVI40!yV%v!yV_!w_+m!w_0wQ?bf3!w_51Af6!tD%xQ!tG4!w_2!s~%n!s~0y!yi0u!wZ+4!wZ'y!wZ/y!wZ;!tc47!tc%z!v8&1!yME!tl%o!tl0{!y`:o!y`:5!u+'{!u+/{!u+7!y^I4!+uN1S?|!y^942!y^n!+uQc!wS29!wS%}!t,&!-,+$?~!wVF42!wV/@0!yD0|!w>+8!w>&@0!w>-@0!w>9!t573!t501!xe943!xe:9!tM'1!tM/1!tM5!xcJ!+xS1S@2!xc:6!xcn!+xVc!vt55!vt03!vt/@2!v\+<Q!&\P,46!sZ04!vo/4!vo7!vZ37!vZ3!wm,!'yg$~O1S@6g03HNS@7Q!s%7!sf&;<g03IVS@8Q4D!#Eg&!vJ$7Q2Q!v$&3Q<2Q!sH8;!sH,S!sH8!+07$4!-?s%@9!sV,t!sV>53!sV&:!sV+=F!sV?7!sV&!t^,=g!sV?;!sV&<!sV+>9!sV??!sV&=!sV+1HQ8<O1S@>!s^?B!s^&?!s^,!xB$S@@!#u6+!yC%!x22!yC+7!yC0AQ?1!yC+A!yC'E!yC>!+V71S@B!t7+>Q@6Q!y6C!uU68!y1D8!y1D8Q!x{C8Q!xmC8Q!x_C8Q!xQC8Q!xC,S@CQ!x>88Q!x0'S@D!w2+!#3M$ef0O1Q@@!'kH%8!+%;$!wL39!wL3E!wL+?!wLZ9!wLD9!wLD9!wLD9!wLD9!wLD9!wLD9!wL0F!$0V&!sO8!wP+G!wP-!+7>$Q2@!#yx%!|b%!{Q6CQ2AQ!x3-Q?[Q!#T]&20Q@!$:0&1~!#TU120!#TU'@6O!#TU$!#TP%@H!#>F&!-Ni$!+F$'<!sm$dO3Q@6O3S@IQ!+2v$@6!sT$!y;3;!y;3J!u6+Af0!y:W;!y:D;!y:D;!y:D;!y:D;!y:D;!y:D;!y:0K!x6$!sK7!y6+L!y61;f1Q20f0!y5+!w@-!,6i1S@M!w@+@!y,$!wAU:!wAD:!wAD:!wAD:!wAD:!wAD:!wAD:!wA0N!wA9:!wA-OO3S@P!wD'+045Q1Sg03JSS@Q!+-}]!s['2dsQ;8!tS6<!w<&S@RO2S@Sf0!$;nG!$15E!&-_'!$0Q@Q1h!$0E$Q;tO2!$01$!+:J1!s+$=S@!$6Q$!+Ux&QO2S@UQ;8O2eS@VQ5YQ4H!uU$!'F_%Q;8!%wp'S@W!&d&%!#by%@X!u^e!&&V$!'h3I!u^&;uf0!u]@!sK$!+5C$!uO$YQ3UQ1sQ@SO2g03KiS@ZQ4DQ@RO2O6OC!-]5N!}81SO3S@[Q@[!+%9$<Q!z$`!~<B=!~<-S@\!zP&~!sP9!}6$S@]O2S@^!zPm!%mQ'!zPK<I!zPB_Q3[Q@UQ;~!wr$`!zC7~!zC-a!zC2b!uQe!%i#$!zCQ<J!zCF<C!zC,c!zC'^O2Q!z>&]!z>XQ@\Q<2Q@^O3S@dQ@d!z;k!z>B>!#5>'eO2S@fO3S@g!#9]8>!#9],S@h!zi%<P!sP8!#9e$S@iO2S@j!zinW!ziSj!ziBk!zi&<P!x@$l!zi6<P!zi-m!zi2n!zif`!ziVk!ziGd!zi,o!zi'j!zi,i!ziZhQ<SQ@jO3S@pQ@p!zin!zlB?!#6+/q!zf9?!#6#'rO2S@sO3S@t!#AN8?!#AN,S@u!{9&q!sP9:!s{%vO2S@w!{9nx!{9R=<!{9Bx!{9'q!xh$y!{97q!{9-z!{92{!uQe!%MS$!{9Q==!{9F=6!{9,|!{9'w!{9,v!{9ZuQ<tQ@wO3S@}Q@}!{9q!{<B@!#IXC@!#6y/~!{39@!#6t&A0O2SA1O3SA2!#Id8@!#Id,SA3!{^%=C!sP9!|[%A4O2SA5!{^m!%Dt'!{^L]!{^AA6!{^&=CO2eSA7!{^6=C!{^,A8!{^1A9!{^fS!{^V^!{^G!#Hv&eSA:!{^&A5!{^+A4!{^YA3Q=FQA5O3SA;QA;!{^t!{aBA!{aDA!#R;CA!#7k-A<!{X9A!#7f&A=O2SA>O3SA?!#RG8A!#RG,SA@!|'&d!sP9<!s{%AO2SAB!|'nk!|'S~!|'BC!|''d!yZ$D!|'7d!|'-E!|'2F!|'ft!|'U>0!|'Gx!|',G!|''B!|',A!|'Z@Q=gQABO3SAHQAH!|'w!|-BB!|-DB!|-DB!#[CCB!#8]/I!{}9B!#8X'JO2SAKO3SAL!#[O8B!#[O,SAM!|P%>6!sP9=!s{%NO2SAO!|Pm!$c?'!|PK>O!|PBP!|P&>6!z#$Q!|P6>6!|P-R!|P2S!uQe!%#Z$!|PRP!|PF>I!|P,T!|P'O!|P,N!|PZMQ>9QAOO3SAUQAU!|Pz!|SBC!|SDC!|SDC!|SDC!#dpCC!#9O/V!|J9C!#9J'WO2SAXO3SAY!#d|8C!#d|-AZ!|u%2@!sP9?!s{%[O2SA\!|um!'L4'!|uK5f!|uB]!|u&2@!zL$^!|u62@!|u-_!|u2`!|uf<!|uVO!|uGe!|u,a!|u'\!|u,[!|uZZQ2AQA\O3SAbQAb!|u&g03M?SAc!$/mF!,vj1SAd!$/m9F!$/mm!'Xw$Ae!$/pYfJQAc!uJ>E!$3I9KQ!/Ec+Af!u[7!-Y:/!$6Y'KQ2;O2SAg!/C#-Ah!sJ3=O2SAiQ2AO3SAj!sD3!/BD'Ak!sA3!/B65Al!sK3HO2SAmQ?oO3!sA3LO2SAnQ2OO3SAo!sD3!/@v,Ap!wY4!,9I%4!-[8V!#777!#7:AD!t_$SAqO2SArO2SAsO3SAt!#7F8D!#Zq&AuO2SAvO3SAw!#7O8D!#Rd'xO2SAyO3SAz!#7X8D!#J2'{O2SA|O3SA}!#7a8D!#A3'~O2SB0O3SB1!#7g8D!#7g&B!s'$3O3SB4!#7g8D!#A4&B5O2SB6O3SB7!#uk8D!#7h&B8O2SB9O3SB:Q8m!{\5D!{\:JQ20QB:!$1V'!/N?OQB:QB:!#3^%SB;!|;%QB:!t@$O2SB!~h%4QB:!,IS&SB=!zB0J!|M%B>!|M/B?!sJ3=O2SB@!|M%BA!sD3CO2SBB!|P%BC!sD3EO2SBD!|S3BE!sN3HO2SBF!|S$SBG!sD3LO2SBH!|V%BI!sD3QO2SBJ!|Y'BK!|Y31AfLf1O2SBL!x&&F!|b5SBMQ2]Q!/Gt&QB:O3SBNO2SBOO2SBPO2SB!t8$RO2SBSO2SBTO2SBUO2SBVO2SBWO2SBXO2f9Q8mQB;QBXf0!s1$<QBWQ8m!+vN$QB:!&}~%ArO5Q1T!s=-~!s=$uO5SBY!s@0!&Gz$AxO5SBZ!s@1q!s@${O5SB[!s@0!%u+$A~O5SB\!s@1dQ4DQB2O5SB]!s@0!%JA$B5O5SB^!s=,!%4}$B8O5SB_O2SB`O2SBaO2SBbO2SBcO2SBdO2g03MYSBe!s]$7!u]+Q2@QB9Q!s>&4!s>,>6QB6!s>'1!s>,=dQB3!s>&A}!s>-CQB0!s>'z!s>,<qQA|!s>'w!s>-PQAy!s>'t!s>,;~QAvg03NmSBf!#5l&8!sF,!#|`d@Q5`!$#@N1!t=$;tQ;t!zW$!#Bm;Bg!tl&;JQ;K!'>>/2EO3SB!'AE/SB!%j\&;MQ;N!';y/!sU%j!#AI2;!'6s$SBkeSBlO8QBiQBl!sl&<=Q<>Q!t23m!#DA2@a!%Ll%012CSB!#qI&<@Q<AQ!tA5<!%mC$SBoeSBp!#Be&vO2SBq!#Bh&uO2SBrO6SBs!t<0!+?f$;SQ;~O2SBt!tM&;8!#;U'CSBu!x@H!+D-V!$&9$!#}G,!#{ID!y++!y-G!uU&uQ<I!&-P%JQ;t!uR%!#FX<4tQ!v$%<C!v$&eSBvQBqQBrO6O=!xB1^Q<_!xB4w!xB4m!xB0x!sd'aQ<b!xB7!%\v$SByeSBz!xB'yO2SB{!xB'xO2SB|O6SB}!xB9<PO2SB~!tM&!xB0C0!xB~!xB$W!xBI`!xB^j!xB&k!xBJ~!vx&!xB'C1QB{QB|!xB4=0Q=1!xB3C2!xB4z!xB/C!&qv&=3Q=4!xB6=!%Lc%C4eSC5!xB'|O2SC6!xB'{O2SC7O6SC8!xB:qO2SC9!tM&!xB1:!xB~!xB$x!xBH!#v'$!xBY=<!%e^%=!xBI!v$%=6!xB,;QC6QC7!xB5QQ=R!xB4<!xB3A8!xB0!'9s&=TQ=U!xB7W!xB&>eSC?!xB&B0O2SC@!xB'~O2SCAO6SCB!xB9=CO2SCC!tM&!xB1D!xB~!#te1!#rgD!xBZ]!xB&^!xBJC!vx&!xB+EQC@QCA!xB5rQ=s!xB4F!xB4E!xB0!&;C&=uQ=v!xB7x!xB&HeSCI!xB'3O2SCJ!xB&B2O2SCKO6SCL!xB:dO2SCM!tM&!xB1N!xB~!xB$k!xBIt!xB^!'+{%>0!xBJM!vx&!xB+OQCJQCK!xB4>CQ>D!xB4P!xB4R!xB0Q!sd'FQ>G!xB6>I!xB&ReSCS!xB'6O2SCT!xB'5O2SCUO6SCV!xB9>!sV$W!tM&!xB1X!xB~!#ln1!#jpD!xBY>O!xB&P!xBJW!vx&!xB+YQCTQCU!xB49TQ9Y!xB4Z!xB4_!xB0!%]%&>bQ>c!xB7e!xB&\eSC]!xB'9O2SC^!xB'8O2SC_O6SC`!xB92@O2SCa!tM&!xB1b!xB~!#h;1!#f=D!xBY5f!xB&O!xBJa!vx&!xB+cQC^QC_!xB$8mQBYQBdQ!#QZ+!#Sz%!#QZ3!s>'!#QZ2!s>'!#QZ2!s>+!#QZ1!s>'!#QZ2!s>+!#QZ$fQAt!'+:&!s>$!x$G!#Ep@6Q5`!$J&N!#Q:$<IQ<I!#Q:@CdQBmQBpO8!s-%QBwQ!#I97<C!#I9$CeQ!#I9%~!z]/f!z]|!#N$$!#I9O!vG+!z]M<J!#I9-<I!z]G!v$$<d!v$&eSCg!#I9-!vl$C2Q!#Gc7<C!#Gc%hQ!#Gc%!vl0i!vl~!vl$!#GcN!vlY!#Gc,!vlI!$6n$6!vl,j!#Gc-!vl%<Q!#F57<C!#F5%kQ!#F5%!vl0l!vl~!#F5S!vlZ!#F5+!vlI!v$$=W!vl,m!#F5-!vl%FQ!#D_7<C!#D_%nQ!#D_%!vl0o!vl~!vl$!#D_N!vlZ!#D_+!vlI!v$$=x!vl,p!#D_-!vl%PQ!#C17<C!#C1%qQ!#C1%!vl0r!vl~!#C1S!vlY!#C1,!vlI!v$$>I!vl,s!#C1-!vl%ZQ!#A[7<C!#A[%!s4$A_!vl2u!vl~!#A[S!vlY!#A[,!vlI!s_$>e!vl,v!#A[1ZQBc!#A[+!#n=&!#A[2!s>+!#A[1!s>+!#A[1!s>,!#A[0!s>+!#A[%fQAw!'0n&!s>$!#ACdWQ5`!$\\N!#AC%jQ<j!#ACAwQBwQBzO8!s-%!#=U<d!#=U%!$T}$zQ<P!zE/y!zE}`!#=UTW!zEUk!#=U/j!zEG!v$$=6!v$&eSCz!#=U-!vl%!#=U:d!#=U%{!~3$8!vl2|!vl~!#=UT!vlY!#=U,!vlH!v$$=W!vl,}!#=U-!vl%!#=U:d!#=U%~!vl$E!vl1D0!vl~!vl$!#=UO!vlY!#=U,!vlH!v$$=x!vl+D1!#=U-!vl%!#=U:d!#=U$D!t@$AR!vl23!vl~!#=UT!vlX!#=U-!vlG!v$%>I!vl,4!#=U-!vl%!#=U:d!#=U$D5!vl$_!vl26!vl~!#=UT!vlX!#=U-!vlH!v$$>e!vl,7!#=U1[QBb!#=U,!$+R%!#=U3!s>'!#=U2!s>'!#=U2!s>+!#=U$fQAz!'1D&!s>$!#==dxQ5`!$j`N!#==$=<Q=<!#==@D8QC2QC5O!s-&!#9O;=6!#9O$D9Q!#9O%q!z,/!#tQ|!#<h$!#9OPx!z,T==!#9O-=<!z,G!#tQ$W!v$&eSD;!#9O,!vl&!#9O9=6!#9O$D<Q!#9O%!vl0=!vl~!vl$!#9OO!vlY!#9O+!vlI!v$$=x!vl,>!#9O,!vl&!#9O9=6!#9O%?Q!#9O%!vl0@!vl~!#9OT!vlX!#9O,!vlI!v$$>I!vl,A!#9O,!vl&!#9O9=6!#9O%BQ!#9O%!vl0C!vl~!#9OT!vlX!#9O,!vlI!v$$>e!vl,D!#9O1\QBa!#9O+!$>a&!#9O2!s>+!#9O1!s>+!#9O%fQA}!',l&!s>$!#97c=JQ5`!$t9N!#97%]Q=]!#97AEQC<QC?O8!s-%!#5I<W!#5I%F!#5I%=C!ym/G!ym}S!#5IS!vG+!ymN^!#5I/]!ymGF!#5I%!v$%eSDH!#5I-!vl%!#5I:W!#5I%I!#5I%!vl1J!vl~!#5IS!vlY!#5I-!vlHI!#5I%!vl+K!#5I-!vl%!#5I:W!#5I%L!#5I%!vl1M!vl~!#5IS!vlY!#5I-!vlHL!#5I%!vl+N!#5I1]QB`!#5I,!$Lj%!#5I3!s>'!#5I%fQB1!&~6&!s>$!#51dkQ5`!$y?N!#51%~Q=~!#51AOQCFQCIO8!s-%!}C=x!}C&P!}C'd!yU/Q!yU}t!}CUk!yUT>0!}C0~!yUGP!}C'd!yU&R!}C/!vl%!}C;x!}C&S!}C'!vl0T!vl~!}CU!vlX!}C/!vlHS!}C'!vl'U!}C2^QB_!}C,!$Vm&!}C'fQB4!&r]&!s>$!}'d><Q5`!$yrN!}'%>OQ>O!}'BV!|u$SO8!s-%!y=<>I!y=&!$6v$_!&d4%!y='!$6v|!$z;%!y=O!&aT-!y=KP!y=/!&a@$!y=C!$6v$e!v$&eSDY!y=-BfQB7!&eb&DQB8!xte5dQ5`!$uqN!xt%!$ut$!xtAZ!xf$]!&c/$!s$,QB!+fX$B=QBVg03POSD[!uN$7Q28!{V&D[QB4!s8&!#9m$D[QB1!s8&!#H2$D[QA}!s8'CQB0!s8$z!s8&!#p~$D[QAw!s8'PQAy!s8$t!s8&;~QAvQD[!$]~%!s;&8QAsf!%M301=Q1TQ!+ZX13Tf1!,fW$O2Q!0y$&!v0$3!{$'\Q1=Q!+Zt$gf1Q!+K52!$P6&sO2SD]!$Jr&rO2SD^O6QBi!tS03[Q@W!$<4-D_QBlQD]QD^O6SD`O9!u'6!+>?1!u'/SDa!0{J'!$ojAG!%#~'SDbf1O4!0{p%!uk5Q1=Q<Dg03QdSDc!sq6F!$hf$DdO2SDeO2SD!$bF'<f1!vI'<KO2!-^x%!vK'!$ZB%QBmQBs!ub9!+':0!ub1g!ub/!ue0DbO3SDh!$r-8G!%&N'SDi!upEeQ!uk;!$qK$DjO2SDk!tN1fO3SDlQ<2f1QDcQ!v/9lO2O5!v13!$5v$!$9\$!v18!'p\1!v11m!v12Q!u{%DiO3SDn!$tc8G!%,4'SDo!v-D=7!v-;!$uQ%DpO2SDq!tK$l!tK$kO3SDrQ<S!v'&kQ!v9C=>!v9%!v;2!#vn%!#zT$!v;9!'^00!v;1s!v;4!v0$DoO3SDt!$wM8G!%0#'SDu!v;EX!v;<!$x;$DvO2SDw!tK$r!tK$qO3SDxQ<t!v,&qQ!vIR_!vI'!vK3!#c|$!#gb$!vK9!'Kl0!vK1y!vK4!v@$DuO3SDz!$zG8G!%3&'SD{!vKEy!vK<!|h&|O2SD}!tK$x!tK$wO3SD~Q=F!v/&wQ!vY_>1!vY,!v[3!#UH$!#Y-$!v[8!'9k1!v[0E0!v[4!vP$D{O3SE!$}Q9G!%?^'SE2!v[D>J!v[<!$~?$E3O2SE4!tK$~!tK$}O3SE5Q=g!v1&}Q!vinQ!vi/!vk3!#K&$!#Nh$!vk9!'&_0!vk16!vk3!v`%E!%wO;G!%9Q'!veEf!ve<!%%S$E7O2SE8!tE$5!tE$4O3SE9Q>9!v,%E4Q!vs|k!vs1!vu3!#Dt$!#HZ$O!$|w$?QBUg03S2SE:Q1=QB>!&5]/D!&5]-E;g03SPSE<Q?!%HW'1!%%V'fFQ2;O1SE=Q4!/7c$!%%o&2SE>O6QB?Q!/7G+1SO!/7F1!%&D&!t|$;QE>QAgf0O6SE?i2N1ApB212N!u+$AQBTQ!u#&@!u#&E;Q!tg&!x:%1Q2AfFQ2=O1SE!'-7$=Q2AO2SEAO6QBA!t[&2A!tU/2A!tO,AQAi!tO%B!tJ-CQBS!u>'!%-k%!%5=$!uB-J!sk'SECp+04BQBBfBQ2CQ4J!&[J$Q2CQ2Y!zp'DO6!t&$EQBR!t&3E!t&2!%+\/!t4'Ep+04AQBDfBQ2E!t4-E!t4-F!t4&GQBQ!v\'F!v\4H!v\&?ofFQ2HO1SEG!v\&?oO2SEHO6QBG!tu&?o!tk/?o!v\,HQAmf0O6!vY-IQBP!tG'H!tG4L!yf+Q?9O1SEIfFQ2LO1SEJ!tO&EIO2SEK!/9D'BHQEIO3SEL!t]&EI!x;0O!t]+!&3v,EIQ2O!&3v&!/'W'!s%$!-o//!&470EI!&47'2OO!&47-QAn!y<%M!ua-KQB!-C9$=QAq!tb-!%0X%!w~'Np+04?QBJfBQ2Q!w~-Q!w~-O!w~&MQBN!%13$fDf1g03TZf1Q2YQ2YQ4^f0O5O2i2O2Hr!t,$O!s+$0SEPg03UkSEQ!%18,7!#M|%!s;04!#N#%!s;01!#N&%!s;/!#o?$B0!s;1z!#N0%!s;0w!#N3%!s;0t!#N6%!s;-!#4}&8QAsg03W?!s@+O2SERQBiQD`g03XQSE!/CN%Q2a!#NC$QD]O1Q@!';s'8O2eSET!#MQ55Z!#MQ'EU!#SAd!$`w%e!#SAK!$`E%g!#U\@!$cB$5Z!u=$V!#OE&O7O9!#Lh$Q!ux0~Q3TQBqO1Q!&#p$2@!&#p%EW!ux4a!ux0!&-|e!$I<%!uxP<J!uxG<C!ux'Y!%&z'!ux$wQB}!ux0<P!ux${O1Q!%{#$2@!%{#%E!$hS3@m!ux0[!uxf`!uxVk!uxHd!ux'\!$^E'7O9!$Gj%!ux0qQ3TQC6O1Q!%uf$2@!%uf%E]!ux4z!ux0^!#l&e2!uxU==!uxG=6!ux'_!$Fz'!ux$<QCB!ux0=C!ux$@O1Q!%p$$2@!%p$%E!&0^3A8!ux0a!uxfS!uxV^!uxHW!ux'b!$3]'!ux$FQCL!ux1d!ux$JO1Q!%iu$2@!%iu%Ec!ux4E!ux0d!uxft!uxU>0!uxHx!ux'e!#|F'!ux$PQCV!ux0>6!ux$TO1Q!%cE$2@!%cE%Ef!ux4R!ux0g!#jkeE!uxVP!uxG>I!ux'h!#q5'!ux$ZQC`!ux02@!ux$^O1Q!%\H$2@!%\H%E!#b#3A_!ux0j!#meg!uxUO!uxHe!ux'k!#j&'7O9!'Iu8!s$%i2P3HDT!sj$Pi2Q4HDT!'VT$Q!s:%!s2Gi2R3Hms!s3$R!s+$!#Cj$Ri2S4__rc!s4$S!uH$Ri2T4Hinv!s4$T!,>m$n211100001012!s/$0!&\o$Mi2U3Hf!#C0$U!sSEV2H!1mk$V!sRC!s+$!/~4%n20!sL-123000i2W1!,cH$Wi2X4Hsok!s4$Xi2Y3Hfb!s3$Yi2Z3Hv!s3%Zi2[5Hpin!v#%[i2\4Hsc!wl%\i2]4Hsc!vz%]i2^2C!x$%^!/FV+f0O6i2_1E!tk$_f0O1Q5}Q4tQ5zQ5|!&i38!/IO-!/ICF2JQ!/HHFf0!tC$!-Um$yQ1!/KCJ!0EaG3!0EaG!/K'I!0Ea`!s-$4SEl!/K'363f9Q5y!/Jd:yO5!-NN&!-L],8tO3SEmQ!/Ep&!-KF,!-KX'!-Kj'!-K|'!-L6'!-LH'!-LZ'!-Ll'!-L~'!/BK:yO1SEnO4SE!su+!/>R$yQ6zQ6zO4SEp!s@'!/D/$!/9C$Q5U!-G+31Q!/k21EqO3SEr!/DU$Es!tR-!sk,4D!tW$WO1SEtO4SE!/Db/Q6@!/Cl&!'N`$Ev!/Er,EwQ!/?s+ExO3SEyO3SEzO3SE{O3SE|O3SE}O3SE~O3SF0O3SF1O3SF2O3SF3O3SF4O3SF5O3SF6O3SF7!#7S%!-nl%!-d`+QO!-nq98uQ!-Le%!/<V'F8!-T?48t!/<V$SF9!xr&EmQ6bQF6Q!/<TH!#[%$!/<T-7MQ7PQ7TQ!/9d8!/,<'!si+!/>z1!-s%NIQ9l!'V[$F:!/59-!-[689l!/4}'!|;$!-[638t!/4w$SF;!v+-cQF!$&Z&!/,J'!-0m-!-+}2!-Xf-8t!/2R$!wB;c!t<$<!t<-fQF4!/2UI>!wB'!/1B+pQ7qQ!/1XMN!wB\F:!/1XD9l!/1XA8t!/1X$SF=!uy-gQF3!w73!-16-N!w7Be!w7>g!t<$>!t<-oQF2Q!'tH'!/1&'82Q!/%C57!tI2!-qo4u!/%0-8t!,p&$F?!,p&$F!-wd%3SQF?!,Rf$FA!s]&!/%088t!/%0$SFB!u&-qQF1!/%3=!/Fy%p,1SQ8AQ8BQ!/$H58GQ!-}?-_!xx`O!xxFpO2SFC!x{Aq!ua$D!ua-rQF0!#5T0!uY$RO2!xr@!t;$E!xu<r!t6$F!t6-tQE~!xu,!-|n/!-|K'8RQ!-w|08!x}2!-w|AFE!,ov$!xu'!xj%FE!-w|98t!-w|$SFG!tw-uQE}!tk/!-v}I!//7%!s@,8VQ8WQ!-v':8ZQ!-s_3KO!-s_hFC!-s_AF:!y<Au!v3$H!v3-vQE|Q!-sQ'8uQ8u!-g_28t!-sQ$SFI!s_,EoQE{!-sT6yQ5y!-sT+!#De$!t&$5y!-sTwyO2SFJQ5`QF!$T]B!tW+Q5y!-sT7yQ!-s<'y!-s<~!-s<&F!$e|HFJQ4YQ!-s%PyO2Q3o!u>$!-rn`F!+b0%!-rn,SFK!#4V6En!#:PAE!/9@,EmQEpQEzg03YeQ1hQ3[g03ZS!s1+[HO3!'W3$3[!#4J&zO2SFLQFL!t'7p!t'1sQEy!#4E+!$>f'!03I$EqO2SFMf!/2c,V!#J9'!,YD_!$AXV;rQ!-Rm'27!-IK'!{eG28O!%a\$q!y3,!+/a'!tYV!+F%%l!t,&EqO2O3SFN!$CIM!-0Q$!so25U!so%O!tu+!'~&B!wy02>f0!/B}$FP!0Jb3F!+8h$!sS%FMQ9W!sA%:t!xD+!#O~'!#Y0&!/VE2!#9i58!ut$!#9i28!uA%!#9i6Es!z@1uQEx!#5x0VQ4DQ5WQ5W!/1K'5!v=$!#4G%W!#5xwWO2SFQQ5`QFQ!#5xIWQ5W!#5x7WQ7S!#5x%W!#;:+!#5x}Q!#5xHQQ4Y!+M@-!#5xEW!#5x%!$Cm$!#5x]!#C+%!#P=&!y7%!#CZAEt!#6&Bu!yc1!#Rz'!w9K!/j&Vm!/j&1!y=B!,~>&3\!/$zH8tQEv!#K%<EwO4eQ!/$#$EmO2SFR!/$&@O6!-}6/8!#Xw'^QF7O3O4SFSeQFSQ!/#z49lO3SFT!sW&Ew!s/'!#WU&!#X,'!#X~'EoQ!-~]+O3SFU!-~_39lQFUO4SFVeQFVQ!-~Z1d!&3l$FW!-~Z7d!&3l$FX!&3l2FY!sQ6=O2SFZ!-~Z$F[!-Ju$F\!-~Z$bQ8mQFYQF\p+03a!s4$[Q4@f9!-~Z5FW!$,4%:2Q6\O!-}v1!t\$!sD&!-~<4FZ!sD-!-~&3F]eQF]eQ8yQ:!tf$dQ8|O3SF^eSF_QF^Q8mQ92Q!-v~-!-=n&Q9MQ9PQ!-;R3!-q\4!+@&&Q9\Q9_Q!-Aq4!-j;OHO!-]67aQ!-g+5!sR2!-g+BQ!-L;6Q9dQ9fQ!-Ir3!-d]9!-_;+!#Y<-RO!-_;?o!sQ=!-`MRQO!-`MKQO!-`MLQ9kQ:5!-`5$F`!#7<$F`!-^j9:5!-`5$Fa!sO&a!sO>ZO2SFb!sO&b!-`59:5!-`5$Fc!sO&c!sx>`O2SFd!sO&dQ!-`58:5!-`5$Fe!sO&eQ!-`58FfeQFfeQ9tQ:5Q9}O2SFgeSFhQFgQ:0Q!-]m'f!$>\,!-]j$FieSFjQFiQ8m!-W3/?`Q:7O4SFkQ!-WM1?`Q:9O4SFl!s@7;O4SFm!s@6!-X%'Er!-]H$FnO4SFo!sk7>O4SFp!s@7BO4SFq!s@7FO4SFr!s@7IO4SFs!s@7LO4SFt!s@7PO4SFu!s@7SO4SFv!s@7VO4SFw!#6D%xO2SFyO2SFzO2SF{O2SF!w7$!wd$~O2SG0O2SG1O2SG2!-Z@$:aQ!-Z&&Q:cQ!-Wv6!-ma7Q:fQ!-Ug6!-k,4!+WA-7IQ?`!#f;$G3!-Ud0G3!-Ud/Q:j!sQ$!-U_,:k!+D</?`Q!-U>&!s1%!+D-3FkeSG4Q8mQFlQG!#a#,!-TzGhO3SG5!uC/SG!#7&&:sQ!-R]2!sU$7!#4R2!-R]8?`!#aY$G8!#aY$G9O2SG:!v$'8!-R],G;!v'-!-R],!-RO1?`Q!-RA&!s1%!v'5leSG<!v'$mQG1!#\<,!-Q}F!/%D7Q;2Q!-On1!-}z4!-Ok??`!#`D$G=!-Ok0G=!-Ok3?`!-Ok/!-O]1?`Q!-OO&!s1%!uv5meSG>!uv$oQG!ui%!#Gt$VO2SG?Q!#N@$!w;%!%8V&!#L2_!#I}%O!#L#BG?!#EO1!tJf!#RU$!#Jt'!tJ=@!#JZ1!}f8!#sU'GA!#PR%!wn'A!#Px$!wn1ErO!-T[4FnO3!wy3!+O4'FnO3SGB!x/+G!,JT5Foe!x+$pQF~Q8mQ;9Q!-SP';BQ!-PA/hO2SGC!zp0!-PA';HQ!-Np9!&IH$Q!~S1!sA'MQ;NQ!~?1!+ZU%!$l#$J!$l#5!+ev8G8!-5A$GDO2QG;!#<s$!-86:GDO1Q!-7y=?`!-7y/;!~u4;!~u,!-7]6Fp!vt%qQF}Q8mQ<0Q!-6R'<8Q<;Q!vf5!-30$!-1d<!&Kk%!vf8!&KH$!vf8!-,?$J!$lD%!vfH:@O2SGE!zN%G!0so'!,~8=GEO1Q!,~$=?`!,~$/!,}r1?`Q!,}d&!s1%!vn5q!vn%rQF|!vJ$QQ!,|Y'<YQ<\!vn7RQ<TQ!,wk<!&J?%!vn9aQ<b!vn:e!vn+l!vnKDO2SGF!vn&E!vn/!,l?9GFO1Q!,l/=?`!,l//!,ky1?`Q!,kk&!s1%!vn5r!vn%sQF{!vJ$rQ!,j`'<zQ<}!vn7sQ<uQ!,er<!&Hk%!vn8!&HH$!vn8!,aM$J!$m`%!vnH8aO2SGG!vn&F!vn/!,ZF9GGO1Q!,Z6=?`!,Z6/!,Z$1?`Q=!#6D+!,Yr6Fs!vn%tQFzQ8mQ=DQ!,Xg'=LQ=O!vn6!,UE$!,Sy<!&G?%!vn9TQ=U!vn:X!vn+_!#66JHO2SGH!vn&G!vn-!,HM:GHO1Q!,H==?`!,H=/!,H/1?`Q!,Gy&!s1%!vn5t!vn%uQFy!vJ$eQ!,Fn'=mQ=p!vn7fQ=hQ!,B$<!&Ek%!vn9uQ=v!vn:y!vn'!,6THG8!,3\$G!&X#%GH!vn/!,6T9GIO1Q!,6D=?`!,6D/!,661?`Q!,6$&!s1%!vn5u!vn%vQFxQ8mQ>7Q!,4u'>>Q>A!vn6!,1^$!,0:<!&D?%!vn8!&Ct$!vn8!,'m$J!$nG%!vnH2:O2SGJ!vn&I!vn-!+|f:GJO1Q!+|V=?`!+|V/!+|H1?`Q!+|:&!s1%!vn5v!vn%wQ!+|:-!+{$$>ZQ!+zK'>^Q>`!vz7WQ>[Q!+v[7!#L|'!&B<$!vb9f!vb+!+moF!#Lr$GJ!vW/!+mo9G9!+mo@?`!+mo/!+ma1?`Q>!#PK+!+mS6Fw!+mS6SGK!s1'Q!+mS-?`Q!+lF%!+mH<FnQ!+lI&O3SGLO4SGMeQGMQ!+lF+!+Ni%!+l+U!s/0!+k{&!s$/SGNQ!+jj,!+kk0!+k`0!+kU0!+kJ6EnO2!s<6tO2Q!+kS-O3SGO!+Ps%GLp!+H]$!+kU;Q?0Q!+kH9!+k;4!+k3'!+k''!+j{'!+js'!+jk4!+jc=!+jL'En!s/'!sA'EtQ?@!vl1!s$5SGPQ!+dc$!+ZiFErQ!+Yj&!/m9$!+YG-!$E@$4Q?JO3!+Y=%!+VUA!$E]'O!+VZ%Et!+W54?NQE!s}$O!tE$9SGQQFUQ4JQ!+VN3!s@$O4SGR!$oI$?RQ!+VI1GNQGOQ!+VD-?VQGLO5!$FH'8QGR!+V6$Q!+RG<!+C8+i!$y=-GSQ?aQGQO1SGT!+R=7Q?cQ?dQGTO2!+R%&GU!#lM%!+O4'k!$M4$SGV!$M7/!+<31GSQGQ!+A_6i!'1y1GW!&~z'!+JS&GSQ?h!tw&X!+1u&GS!~u'k!sA&YO!+QjH?rQ!uf0GUQ!+LDC!u2-!+LD8!tg,!+LD'!t_:!$REI!1kh1SGZ!0ve$G[Q!$RK3lO2SG\Q1!+Q1OyO1SG]O3SG^Q!$RdFnf1O2SG_O!$Rg8SG`O2!s$3!uh$!+Q4?l!zP0a!w`4!z'+G_O3SGb!yz@a!wn/GZ!y_5a!wn-Ga!wn;!to&?wQGT!+Py,!t\+!v1+o!{a'c!yU@w!{a:m!xQ3d!u$+!+Q#'w!yp/w!u$9!yhI4!1oj1SGe!yh&fQ!yh340O2SG!3C#$!yh@!yRI4!+^3$Gh!yR<i!yRH?_Q?{QGT!+Pu,!y9,xQGhO3SGj!wR?!%/t$0!z30k!yL0e!wJ+!+Po&Gk!yL/k!wJ;!t]2zQ?~O3SGl!t]E1!t]0m!yD941!x,3!#46+!+Pc&Gm!tx/m!tx7!yBJ!1s21SGo!yB&p!yB54O2SGq!yBl!1s;>SGr!y?H!wP0!+Pc&5!}d's!wYE4!wY0t!y80o!w>+!+Pc&Gt!w>/t!w>9!t51@3!xU:5!w@3!+X@+!+PS'3!t=-@3!t=5!xS?@B!x8&v!x858O2SGw!x8l!1uY>SGx!x8H!vR0A!vR/!+@,,!+P-08!x&0y!wa/y!vJ7!st%!+E$+=!+@{&FQ@>Q!+A^,SGz!+K=2!s\/!tR/9!tR0{!+K=,G!+[2'!+K=3!+;},!+BO'N!tR$OO!+G\5SG|QGz!+G_5!+A/,!+GD'K!+DC'!+=n1!+C~,SG}!tX;!+:'&SG~Q@HQ!+BiB=!'CT9!+Bf9d!%QV8=!'WdC=!'WdC=!+=VC=!+=VC=!'WX,!'Ff8=Q!+QZ3!v{$!+Ak+SH0!vE5<!vE:!+Ak=[!%X%8<!'[QC<!vkD<!vkD<!vkD<!vkD<!vkD<!vk5SH1p!+Uo$SQ!+A8off0Q!+>l-@XQ!+<R+f!'}7+e!'X1$SH2!'X4PgQ@g!'KF&H3!'axbq!u/&~Q@sf0Q!+9X-@bQ!+7>+s!u/,r!u/'4!u/QtQ@t!u/+5!u/c~!u/%<PQA1f0Q!+3v-@nQ!+1\'A1!'\C+0!u/'6!u/PA2QA2!u/+7!u/bA<!u/&qQA>f0Q!+,l-@{Q!+'R'A>!u/,=!u/'8!u/Q?QA?!u/+9!u/cI!u/%=CQAKf0Q!+#=-A9Q!'|{+K!u/,J!u/':!u/QLQAL!u/+;!u/cV!u/&dQAXf0Q!'xA-AFQ!'v#+X!u/,W!u/'<!u/QYQAY!u/+=!u/bB4!u/%>6QB6f0Q!'px-ASQAT!%2Q'CSH>!'WlP7QB7!tw+?!'nF~!'nF5E!'nFCE!#9sCE!#9sCE!#9sCE!#9sCE!#9sCE!'n:-H!+%[%!'n:7E!']P&HAO2SHBf0Q!'lC-A`Q!'j%'H!'}J+H!'}J%SH!'j+SH@Q2AQHBO3SHDQHD!x^+EQ!'j&HH!%/>5SHF!#I\4HO2SHG!#I\kJ!#I\>H!%W+$!s$0!#I\0!'j,BG!uM2AfO3SHI!uM5GO2SHJ!uM,!'iY$!'iA$!'i+$!'he-AmQG]!#VD$!'hC$!'h+=I!uX@K!uX;!|l&E9Q>9QE8O3SHL!#A$8F!z'+MO2SHNO3SHOQ!'dU'A!#[^+JQ20QHO!#AM'!wc$!z$OHOQHO!yr+Q!v_%QHO!tU$O2SH!xW%4QHO!'d@'HSQ1TQ!'cz$!'cb$!'cJ$!'c$-BF!vn$SHT!s@$!wf$!'bD4BLQ!'pF2SHU!'b2/HOO3SHVO2SHWO2SHXO2SHYO2SHZO2SH[O2SH\O2SH]O2SH^O2SH_O2SH`!'b2&HQQH`!'b2$HRQH_Q!'b2'HO!$9@%De!'b2-HO!$5o%DjO5SHa!s@0!$2A$DpO5SHb!s@1q!s@$vO5SHc!s@0!$'=$D|O5SHd!s@1dQ4DQE3O5SHe!s@0!#|9$E7O5SHf!s=,!#xT$HMO5SHgO2SHhO2SHiO2SHjO2SHkO2SHlO2!&34%HL!uX+Q2@QHN!s>&E9!s>,>6QE8!s>'5!s>,=dQE4!s>&D~!s>-CQD}!s>'x!s>,<qQDw!s>'r!s>-PQDq!s>'l!s>,;~QDkQ!'b$4DeQ!'`=>GO3SHm!#{=-SH!$J0&!'`=5!sU$o!#{l/BkeSHpO8QHnQH!1;i&!$;E$!t#3q!#80+!'_v1!sz3oeSHr!#8O%D!wL$s!#8R%D!w_$tO6SHu!su-uQBvQHsQHtO6O=!tZ1^Q<_!tZ4v!sc-!'\60!tZ3yeSHw!tZ'qO2SHx!tZ'pO2SHyO6SHz!su,C0QC1QHxQHy!tZ4!$6u$!tZ3{!sc-!'XN0!tZ2C4eSH!#G<&DwO2SH}!tZ'vO2SH~O6SI0!su-:QC;QH}QH~!tZ5QQ=R!tZ3I1!sc-!$4p0!tZ3>eSI2!tZ'}O2SI3!tZ'|O2SI4O6SI5!su-DQCEQI3QI4!tZ5rQ=s!tZ46!sc-!'P~0!tZ3HeSI7!tZ&E4O2SI8!tZ&E3O2SI9O6SI:!su-NQCOQI8QI9!tZ4!$09$!tZ3;!sc-!'M>0!tZ3ReSI<!tZ'8O2SI=!tZ'7O2SI>O6SI?!su-XQCYQI=QI>!tZ4!'Ij$!tZ3@!sc-!'IV0!tZ3\eSIA!#B#&NO2SIB!#B&&MO2SICO6SI!#Iz,CbQCcQIBQIC!&Ae&HaQHl!#5W,!#7r%!#5W3!s>'!#5W2!s>'!#5W2!s>+!#5W1!s>'!#5W2!s>+!#5W$fQDl!'F&+DjQCdQHqQHrO8!s-%QHvQ!}M0fQCg!}M/!sK%{Q!|>0iQCj!|>/!sK$I1Q!{/0lQCm!{//!sK%6Q!yx0oQCp!yx/!sK%;Q!xi0rQCs!xi/!sK%@Q!wZ0uQCv!wZ2bQHk!wZ,!#<4&!wZ3!s>+!wZ2!s>+!wZ2!s>,!wZ1!s>+!wZ&fQDr!'0%+DpQCw!w4$wO8!s-%!vu4yQCz!vu/!sK$!vu3|QC}!vu/!sK%!vu1D0QD1!vu/!sK%!vu1D3QD4!vu/!sK%!vu1D6QD7!vu2cQHj!vu-!#?i%!vu4!s>'!vu3!s>'!vu3!s>+!vu%f!vr$q!s>,D8QH{QH|O!s-&!v83D:QD;!v8/!sK%!v82=QD>!v8/!sK%!v82@QDA!v8/!sK%!v82CQDD!v82dQHi!v8,!#Ba&!v83!s>+!v82!s>+!v8&fQD~!&f2+D|QDE!uj$2O8!s-%!uS4GQDH!uS-!sK&!uS2JQDK!uS-!sK&!uS2MQDN!uS2eQHh!uS-!#Dt%!uS4!s>'!uS&f!uP$d!s>,DO!u,$7O8!s-%!tn4QQDR!tn/!sK%!tn2TQDU!tn2fQHg!tn,!#FJ&!tn'fQE9!&Qg+E7QDV!tH$<O8!s-%!t14XQDY!t1-BfQHLQ!&L['HMQDZ!sZ$A!&Jp3HReSIE!tc$SQH^QD[!sa$!&Jn&HNQD[QE9!&Jn+E8!s8$5!&Jn+E4QD[QD~!&Jn+D}!s8$x!&Jn+Dw!s8$r!&Jn+Dq!s8$l!&Jn+Dk!&Jn5Dffn!u_-!&J4,i!&J4<DfO2SIF!#@K&eO2SIGO6QH!sq/_QHpQIFQIGO6SIH!&6,4!&IYLI!&IY+II!&IYE!&5a8H!sl-J!t=+!&4T$i!&IN8!#GF%QHqQHu!u86!&I/<IIO3SIK!#]78I!&I/+IL!&I/[H!sl-M!tK1JO3SIN!&7;'!ue9!&I+6!#>+%!#>I$!ug6!&He3!uY%ILO3SIO!#_S8I!&He+IP!&He[H!sl-Q!tH$N!tH$MO3SIR!&:+'IMQ!uoC!&Hb9!#<[%!#<x$!uq6!&HC3!uf%IPO3SIS!#a|8I!&HC+IT!&HC[H!sl-U!tH$R!tH$QO3SIV!&=,'IQQ!v#R!&H@:!#<#%!#<D$!v%6!&Gy3!uv%ITO3SIW!#d]8I!&Gy+IX!&Gy[H!sl-Y!tH$V!tH$UO3SIZ!&@>'IUQ!v7_!&Gv=!#<@%!#<]$!v95!&GW4!v-%IXO3SI[!#gN8I!&GW+I\!&GW[H!sl-]!tH$Z!tH$YO3SI^!&C_'IYQ!vGn!&GT>!#=N%!#=k$!vI6!&G53!v>%I\!#jL:I!&G5dH!si+!t?$^!t?$]!t?$!u]&]Q!vK|!&G+@!#?E%!#?b$O9SI_Q!&G/$H]Q!&G&7F!$1J-I`QE<QGP!&F}4QE=Q!&Fe&E?pB!&F',H\!&F'2!sm,!&F'+QE@Q!&Eq&!&EH1H[Q5!&DD,F!&EH$!&E2$DQBBQEDO6SIa!sU$EQHZ!sU3EO2Q!&DS$CQBDQEFO6SIbQ8mQHTQHY!&D<2!tm,!&D<&G]Q!&D5'G]O2SIcO6QHT!t7&G]Q!&BV,G]!$/-&QIc!&D56HX!&D52!t@,!&D5&EIQEJQEKO6QELQ!&B;1HW!tG&DdQ!&A{$AQBJQ!&Aa&HUQHVQEP!&?\/!#Dy$HN!s;0!#Ex$E8!s;15!#D>%!s;/!#J7$D}!s;1x!#DD%!s;0r!#DG%!s;0l!#DJ%!&A&7DfQERQHnQIHQ!&@m4IFO1Q!&@^-EUQEV!#C{&O7O9!#Ap$!&>V5HsO1Q!&>G-EXQEY!#bo'!sa$vQHz!&<?5HxO1Q!&<0-E[QE\!#WO'!sa${QI0!&:$5H}O1Q!&9q-E^QE_!#Sn'7O9!#PX%!&7i4I3O1Q!&7Z-EaQEb!#Pr'!sa$6QI:!&5R5I8O1Q!&5C-EdQEe!#N['!sa$;QI?!&3;5I=O1Q!&3+-EgQEh!#M%'!sa$@QID!&0|5IBO1Q!&0m-EjQEk!#L4'!&-e%SId!#Kx0!s$,!{?$!&-MG!s24!&-R/!s+$!&-J%!s+$T!&,AGU!sLH!&-5c!tl$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$!&,S1!t+$!&,N%|Q!%WJ%{Q!&%S;{!&%S:{!&%S'!&%B~!&%B9~O4SIe!s@'!2@D$!&%:$!2DR42Q5!1GV1SIfO4SIg!sf1@Q6~!t$&h!&$7,IiO3SIjO3SIkO3SIlO3SImO3SInO3SIoO3SIpO3SIqO3SIrO3SIsO3SItO3SIuQ!%~}1ItQ!%|11IsQ!%{,1IrQ!%xD1IqQ!%w@1IpQ!%uN1IoQ!%r}1InQ!%r#1ImQ!%p@1IlQ!%mE1IkQ!%lv-IeQIj!%lv6{!y2$!yX,!%]|+{!%]|p8dQ5`Q8d!%]qI{Q5{!%]q7{!%lk+{!1a%~!1a%'!%d}H8d!%lkT{!%]q%{!%lkJ!%l?8!1\9%!#Y#$!%];6Ie!%];/IgQIiQ!1_{$FLQ!%[8$IfO!%d[6Ig!sa1!|a+!&[v%5!->E+!%lk%~O2SIvQIv!%tN5IhO4eQ!%[v@!%[r;IuO3O4SIweQIw!%[r%!%[a'Ih!s/'!~m'Ie!%[O'SIx!%[K6IxO4SIyeQIyQ!%X9$!%O8$!%Nn'!%NZ$!%NF$FmQG0O2SIzO2Q!%H7'IzQ!%E>+0QG>Q!$vr&!$vp2>qO4SI{eQI{!$vAg4]Q!-c'0SI!$uQ/!$v1`6~!$us1SI}!-bH/!$uq~!$uqi6~!s/,!-]zCI~!$uf+?HQ!-O8'!$tA16~!$tA&9SJ0QIx!$t?7!s@$O4SJ1!$t?:I|QI}Q!-K>/J1!$t-G!$ss$J0O1SJ2!$ss>J!#P|$2ZO3SJ3Q!$s\CJ0!$`$+!$sA:!tE%4!$sA6!sA%5O!$sAK!u40J3!$sAD!to-!$sA8!tg,!$sA'!t_:!$`f8!$rp-!$rdS{O1SJ6O3SJ7Q!$qxRGa!v+4!$qWC!wu/!$qW7!wm-a!v+;!wT'wQJ2!$qW,J3Q!$q@C!tN/!$p}7!wT-w!tN9!wL:!$pT,!$pHFJ7Q!$o\OJ2!$o\,J3Q!$oN@Gk!u`0!$o;7!w0-k!u`;!t<+!$o,?Gm!t<0!$nW7!t<-m!t<7!vt:!$n-,!$mzFJ7Q!$m9LJ3Q!$lz@Gt!uN0!$lg7!uN-t!uN9!$lg3!sz/!$lL7!sz,!$lL'!sz-!vH:!$l>,!$l2FJ7Q!$kIX!u4-!$kI5Gy!v0/y!u46!$i+$G}Q!$gq'H0Q!$`n,H2QH3QH4QH5QH6QH7QH8QH9QH:QH;QH<QH=QH>QH?QHCQ!$M4:!$Lf-!$LZFJ7Q!$KqS!$KK-!$K?OJ6O3Q!$JV=!$Ir$!$IR$!$Hq$!$Hd$!$HVI!#7u$8QHYO2SJ9O2SJ:O2SJ;O2SJ<O2SJ=O2SJ>O2SJ?!$G\,J?!$G\'J>Q!#|s'J=Q!#e1'J<!#e12!#`~$I~!#dvOJ;!#dv8I~!#dvIJ:Q!#dS'J9Q!#d0$!ui$!#d08I~!#d0+J6!#d0+J6O2SJ@O6QJ8!#bg%J6!#d0-J6!#d0'J@!#d0NI~!#d0C!#\8~!#\8~!#\8~!#\8V!-gq'102!t3$!s'$!tR%!sF=i2`3A0!x;%`i2a3A0!&d7$ai2b3P2'!s3$!&dg$Mi2c2C!vs%!&gQ$^i2d2C!u9%d!s+%i2e3C5!sw%ei2f3C7!&7j$fi2g3C6!xD%gi2h3U2!s3%hi2i3U2!%kU$ii2j3U2!sZ%ji2k3U2!t`%ki2l3U2!t<%li2m3U19!s3$mi2n3U1!#T$$ni2o2U!s?%oi2p2U!s>%pi2q2U!sq%qi2r4HIM!/8e$ri2s3FR!/8f$si2t3Pz!3jM$ti2u3Pza!s3$ui2v3Pin!s3$vi2w5Pstr!$Cy$wi2x2PS!s2$xi2y3MO!s?%yi2z1!&k}$zi2{3MZ!s>%{!s9'|3_H9!wl$|i2}3HG!za%}i2~3_H8!s3$~!yT7!yz/i303_H7pB0130!sSE13_H!yP$31!sSE23_H5!sS$2!sSC!sF+0!ss;33_H4!ss$3!sSE43_H3!sS$4!sSE53_H2!sS$5!sSE63_H1!sS$6!uwE73_H!s3$37!sSE82_H!sR$8!sR?!|[$393HflpB2139i3:3HIN!s`$:i3;4HOUT!s4$;!uDE<5H!zG%013<!tqE=3HPB!sS$=!sSE>3HHD!sS$>!sSE?3HPV!sS$?!sSE@2HW!sR$@!sREA2HS!sR$A!sREB3Hsp!sS$B!sS=i3C2RF!wB$Ci3D2Ch!s2$Di3E2Cp!s2$Ei3F2Cw!s2$Fi3G3Hol!s}$Gi3H3Hao!s3$H!weEI4Eout!sT$I!sTEJ3Ein!sS$J!ubEK2Lh!sR$K!sREL2L!v5%L!sREM2Lw!sR$M!{+EN2HC!sR$!z|%4i3O2MF!s2$O!t8C!sL$5!sLH!}_FP3HR!tY%P!sSC!wNC!sl$7!sLH8!xBEQ2Zs!sR$Q!sxHD!v/HE!sLHF!x/C!v{%i3R2MP!s2$R!w/ES2M!}E%S!tRH!#65ET3Hpb!sS$T!syH8!syEU3Har!sS$U!sSEV3Hsc!sS$!#CV?!{X%W4El!2~k$3Wi3X3Eh!s3%X!xxEY3Ew!sS%Y!sS=i3Z3HS!#;@$Zi3[3HRZ!s3$[!t/E\2H!#8&$\!u>+0!u>;]3HDIpB213]i3^2P!#;X$^i3_2P!#<9$_i3`3P1!s?%`i3a3P1!t9$3ai3b3Hs!#5,$bi3c4reg!uP%co").
Qed.

(* [comment removed for export] *)
Ltac open_min :=
  let RF := fresh "RF" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let Pstrm := fresh "Pstrm" in pose proof (dp_strm _ _ _ HP) as Pstrm.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma le_bytes4_m1 : Z_to_le_bytes 4 18446744073709551615 = Z_to_le_bytes 4 (-1).
Proof using . apply Z_to_le_bytes_mod_eq. reflexivity. Qed.

Lemma x30_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xd98)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xda4)) : word) M s6p_rom)
    /\ DI m1 M (set_last_flush X (-1))
    /\ getr R 2 = zw SP /\ getr R 12 = zw 0
    /\ (forall r : reg, reg_in r [10; 12]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m X HDI HRG. open_di HDI. open_hregs HRG.
  run 10%nat NoDirs NoReads NoBounds (@nil Z).
  di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KLastFlush].
  ex2. split; [exact Hms|]. split; [the_DI|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

Lemma xec_blk : forall regs m,
  getr regs 2 = zw SP ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xe54)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xda4)) : word) m s6p_rom)
    /\ getr R 2 = zw SP /\ getr R 12 = zw 0
    /\ (forall r : reg, reg_in r [12]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m P2. open_min.
  run_gen [(2, EVar 33%nat)] 6%nat NoDirs NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

Lemma xe8_blk : forall regs m,
  getr regs 2 = zw SP ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xf50)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xda4)) : word) m s6p_rom)
    /\ getr R 2 = zw SP /\ getr R 12 = zw 1
    /\ (forall r : reg, reg_in r [12]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m P2. open_min.
  run_gen [(2, EVar 33%nat)] 6%nat NoDirs NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma reg_in_true_In : forall (r : reg) l, reg_in r l = true -> In r l.
Proof using .
  intros r l. induction l as [|x l IH]; cbn [reg_in]; [discriminate|].
  intros H. apply Bool.orb_true_iff in H as [H|H].
  - left. symmetry. apply bv_eq. unfold bv_eqb in H. apply Z.eqb_eq in H. exact H.
  - right. apply IH. exact H.
Qed.

Lemma epi_blk : forall regs (regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> FRM m regs0 -> getr regs0 1 = ra -> getr regs 2 = zw SP ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xda4)) : word) m s6p_rom) (mkst R ra m s6p_rom)
    /\ getr R 2 = zw sp /\ getr R 10 = getr regs 12
    /\ (forall r : reg, reg_in r [1; 8; 9; 18; 19; 20; 21; 22]%bv = true -> getr R r = getr regs0 r)
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 10; 18; 19; 20; 21; 22]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs regs0 m1 m X HDI (C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22) P1 P2. open_di HDI.
  pose proof (dsh_ret _ _ _ _ _ _ _ _ _ _ _ HH) as Hret. rewrite P1 in C1.
  pose proof (u64_range ra) as U1. pose proof (u64_range (getr regs0 8)) as U8. pose proof (u64_range (getr regs0 9)) as U9.
  pose proof (u64_range (getr regs0 18)) as U18. pose proof (u64_range (getr regs0 19)) as U19. pose proof (u64_range (getr regs0 20)) as U20.
  pose proof (u64_range (getr regs0 21)) as U21. pose proof (u64_range (getr regs0 22)) as U22. pose proof (u64_range (getr regs 12)) as U12.
  run_gen [(2, EVar 33%nat)] 20%nat NoDirs
    [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42); RVal (EVar 43)]
    [(36%nat, 2 ^ 64); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64); (42%nat, 2 ^ 64);
     (43%nat, 2 ^ 64)]
    [bv_unsigned ra; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9); bv_unsigned (getr regs0 18); bv_unsigned (getr regs0 19);
     bv_unsigned (getr regs0 20); bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 22)].
  exists R. split; [exact Hms|].
  split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|].
  split; [| fr_weak Hfr].
  intros r Hr. apply reg_in_true_In in Hr. cbn [In] in Hr.
  destruct Hr as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]; first [rewrite P1; reg1 HR Hfr | reg1 HR Hfr].
Qed.

End Walk.
End FXG.
