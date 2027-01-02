                                                  
(*                SPEED edition (             ,           ) of this       text: proof-only (    ): each `etransitivity; [vm_compute; reflexivity|].` (a ROM cell read, 28-29 s) becomes `match goal with |- ?l = _ => let v := eval vm_compute in l in transitivity v; [vm_compute; reflexivity|] end.`, the same middle term (the vm normal form of the left side) computed first, so vm_compute never runs on a goal holding an evar (                    ); and the four 44-step runs (pro_a's three statuses, pro_a57) over a text-local symex_open (E1/SymEx2Tac.symex word for word, its five side-condition asserts left open, each closed in its own sentence by symex's own tactic and run_gen's tail; run_open_gen = this text's run_gen over it;                     ); statements unchanged. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_6_free Defl6_M_free DeflSlow6_M_free.  (* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u CalleeKits6u TreesRod6u TreesApi6u TrApi6u
  FillWin6uA DeflBlkApi6u DeflKit6u FlushPend6u DeflSlow6u_8 DeflSlow6u_9 Defl6uApi.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Defl6u_1 () := KReplay.lz_vm "#%$zC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00C<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b3D6U8Defl6u_13FXG4Walk:dstat_liveC:!t,Z8ZlibSpec6zmodel<DeflateState9ds_statusI!u}+4Init5Logic2eq00C8!tH[PropExec4getrK!vaD!wv>1Z!wo/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zw!sp_8DSLayout6p_strm!xE\!yL+9DeflKit6u7DI_init!szj6uApi8DEFL_K6u!s{o9!s{$FR!s|l!uu$2DI!{'83and00!w{_7BitsLib2BR!u#e6Segs6u8s6u_segs!uypFdC56Stdlib6ZArith6BinInt1Z3mul!#3Kx>ds_lit_bufsize!uGpRZ!#5O|window!t-y7ds_prev!t+}head!t+}strmI!#75>0!w^~_!y]`!t-@<ds_hash!t1$!#;:9x00!s@29Datatypes6option00I!#;\Z6CatSim6msteps!#<Mgmkst!#4Gk7s6u_rom!#@^v3FRM!#7/_RomRead9rom_clear!#5E<sub!sC=pow!xQ<4bool!#9#`9!#>n$Tac6reg_inK!t;<list!#@j3!sF31K!t{A2!t{_6MemRel9!s7$_out!v8=prod00K!sFA1!#<Yf6BR_out!#BIg;dsl_scalars!swh:dsl_arrays!#4Tk9TreeM!s0$tree_len!t{i9dsl_pendA!y;f6mapped!tgh8dsl_SIZE!sth=p!u[$ing_bufC!#D77notK!#8#B!|Yg5cell!x+i8p!#@5%!u/<3na!#3G>!sE$1!zel6ZIface7arr_len!s~xget!#Myjprev!srkhea!{_aZ!#4>&z!#4>i!sw'9zsl_inpu!#>De<DeflBlkApi6u:zsl_outA!#Nhp6RZmisc!syo3CST!usr5rod!unq3GDo!|@s3arr!#GQx8cs!yk&!#A};ad!#P~<6of_natC!#6o;length!u2y:cs_out_!#N@{<cs_avai!|,$!uz<2le!#]j?1!#:F76eq_ind!z8o<region_facts!t}>t!#4>g6zp!#CCc!sr'5zp_in!v&o9dsh_flush!s|o8!#AP$_iC4!v|&9micromega;ZifyClasses;rew_iff!zY$!xl2Peano2lt!siB5mkrelI!#>0?0!xS34Znat5Nat2Z6inj_lt!#d~72eq01!sb>9is_nonneg!y\<>pow_po!sN'!#Sk7!#f5$0!sj<:pow!sf9!u^,:comparison!sp>7!sL%eI!vr5:ZM!v},!s\$!xr$!#UT=!#NL$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#SgA1!sxA=!sx0C!xo<4find!#;X;3fs!#;u,5Lists7ListDef3nth!#6N[3D6S@!#@i,_free3ZRF!tY=snd!#pb@;bv_unsigne!#:Hj6uApi5dpu_S!sxo8dpu!#pzn!s{$6dpu!#:6l!sy,za!#J0ip_zalloc!tpuf!tph8zp_zfree!#bFv9frame_im!#9t82or!#i6]!#JL86zrh_S8!#G5<modulo!tDr9zrh!{B$8!t#r7zrh_PB1!s}r5zrh_OC;!xap7dfh_img!#jhd9u64_range!{Jh:zsl!}='!#\Dd4cell!#V-l!}3%!sulstat!#xIe4DS6u9ds6!#7Y%!#C];add_0_r!t@j;!t@&atus!#4?wmask_!x/$!#4?68!#OX$_rC3!#<b$7tactics<f_equal_help!#?>59SatDivModCZ_mod!#GZ%!s,&!#E~?2!#C7D2!#C7H!#D%E3!sIE4!#NLoapart_ij!{G_:FillWinMem5!sv$!#B_p:zr_!#TE$sK!#C|96Forall02I!#3E^!#t;$8sideco!$/2b!st+c_deno!#U;_!#u}+3mkE!#Ec<app!t5i6NoVa!#k``!ss,2F!#xri3F0'K!xOo1K!$A^?5Instr;branch_!sX&!|6_!$:|+4e!#3>$!sto!tjq;!w0p3!stf6!~c%!u^a!th45!xrT2!sXT5!#WsE8!sJF7!#Ht75False!#4\`!$BW-ed!#;V?3!twF6!#;WH3!#Cte<cell_read_a!#h/<9mod_small!#ajA9and_morph!sOB6eq_if!#|/88!#c>$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#d<Dapp!x'F5!#?jD7!#Jad3rdn!$#KC1!$R#:?!s<26BvBase=bytes_le_to_Z!ubF3K!#ddF2!#?^B1!#>he9scs!#>in=!tj%_of_rev!#i;73a!#:qs3!u3i7pins_okI!tjo!#5xkvv!u\i8vb_go!#BGk8f!sup7rg!su$I!#=Ql!#Gxf7flat_ok!sqf6sok_ok!#3kJ>Riscv!sE+8store!tXb!w5,>symex_!s{'!#>%2!#uJ%e!#t`Ee!#8XA7!#vY%!#_j<to_na!#46i8!y]&!zTj;!vE&ound!#^^q4dfCu!#E3e9sym!#[-$!$_QA3!|igsentry00K!srm1I!u{p!~Tg3run!yWj!uZ$!ti%!$T$=N00!#r7@5bv_eq!#5#fregs!#5#j_reg!#8Njchang!$E[`!st-sr_pi!$H:`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#D3d!vF+_lo!#l\\7CatExec6wbytes!#HYRZ_to_le_!sc%!$3^nDI_st_top!uQdD!$;b$_!tz0!$1f9x!#I\a!#Qe$@cell_write_other!#s?qB!t--same_!#=]`!$[O&@!$[O'_!x|&!wA\StoreOk<!sn%_grows!#l[;tra!#39g6s!$L]c!#4y+:!$\Z$_sub!y$g!s7$_out!vy'!sze>!sz,refl!ttgsub_franges_here!wy,7!#E,%?Relation!$<p+flexivity!sTEBPreOrder_R!s]&e!#Ev;;le_preorder".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
Definition dfCu : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrU.f_deflate + 0x84)); (addr! (AddrU.f_deflate + 0x110)); (addr! (AddrU.f_deflate + 0x14c)); (addr! (AddrU.f_deflate + 0x150)); (addr! (AddrU.f_deflate + 0x174)); (addr! (AddrU.f_deflate + 0x204)); (addr! (AddrU.f_deflate + 0x23c)); (addr! (AddrU.f_deflate + 0x250)); (addr! (AddrU.f_deflate + 0x260));
       (addr! (AddrU.f_deflate + 0xe2c)); (addr! (AddrU.f_deflate + 0xe3c)); (addr! (AddrU.f_deflate + 0xe44)); (addr! (AddrU.f_deflate + 0xec8)); (addr! (AddrU.f_deflate + 0xf1c)); (addr! (AddrU.f_deflate + 0xf28)); (addr! (AddrU.f_deflate + 0xfec)); (addr! (AddrU.f_deflate + 0xff4)); (addr! (AddrU.f_deflate + 0x11c8)); (addr! (AddrU.f_deflate + 0x11e0)); (addr! (AddrU.f_deflate + 0x11ec)); (addr! (AddrU.f_deflate + 0x11f4));
       AddrU.f_flush_pending; AddrU.f_putShortMSB; AddrU.f_adler32; AddrU.f_deflate_slow; (addr! (AddrU.f_deflate + 0x1224))] [].

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Record DFH (ROM : (word -> option byte) -> Prop) (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs)
           (ds : deflate_state) (flush : Z) (ra : word) (sp : Z) : Prop := {
  dfh_K : DKH ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u;
  dfh_P : DPTRS6u S p zp;
  dfh_I : 0 < zp_in zp \/ cs_avail_in (ds_strm ds) = 0;
  dfh_img : rom_clear mem AddrU.img_lo AddrU.a___init_ssp_1 }.

(* [comment removed for export] *)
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
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS6u S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation BRm := (BR s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc (DeflKit6u.Fd S p zp ds sp DEFL_K6u) mem S p PBL).
Local Abbreviation RZ := (DeflKit6u.RZ ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation GD := (DeflKit6u.GD S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation GDo := (DeflKit6u.GDo S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).

Let HL : ZRH6u DEFL_K6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

(* [comment removed for export] *)
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis TFBITS : tr_flush_bits_run6u.
Hypothesis ADLN : adler32_null_run6u.
Variable SSAFE : deflate_state -> Z -> Prop.
Hypothesis SLOW : deflate_slow_run6u ROM SSAFE.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac other9 A :=
  apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.

Local Ltac scalar_head UPD :=
  intros m s v HB; pose proof HB as (A & B & C & D & E & G & H & I & J);
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6_SIZE, dsl_SIZE; try lia; exact A|];
  split; [apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9 D|];
  split; [dsred; exact E|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia); [exact G | intros x Hx; apply (HFS_d S p zp ds sp DEFL_K6u); cbn in Hx; unfold ds6_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact H|]; split; [apply mapped_wbytes; exact I|];
  intros x Hx; apply wbytes_grows; exact (J x Hx).

Lemma BR_st_last_flush : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 76)) (Z_to_le_bytes 4 v)) (set_last_flush s v).
Proof. scalar_head (dsl_upd_last_flush s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
Lemma BR_st_status : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 8)) (Z_to_le_bytes 4 v)) (set_status s v).
Proof. scalar_head (dsl_upd_status s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
Lemma BR_st_wrap : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 48)) (Z_to_le_bytes 4 v)) (set_wrap s v).
Proof. scalar_head (dsl_upd_wrap s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.

Local Ltac di_scalar BRL :=
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BRL; exact HB
  | split; [ dsred; eapply (RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia] | dsred; exact HS3 ] ].

Lemma DI_st_last_flush : forall m1 m X v a, DI m1 m X -> a = S + 76 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_last_flush X v).
Proof. di_scalar BR_st_last_flush. Qed.
Lemma DI_st_status : forall m1 m X v a, DI m1 m X -> a = S + 8 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_status X v).
Proof. di_scalar BR_st_status. Qed.
Lemma DI_st_wrap : forall m1 m X v a, DI m1 m X -> a = S + 48 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_wrap X v).
Proof. di_scalar BR_st_wrap. Qed.

(* [comment removed for export] *)
Lemma cset_adler_io : forall st v,
  cs_input (cset_adler st v) = cs_input st /\ cs_out_rev (cset_adler st v) = cs_out_rev st /\ cs_avail_out (cset_adler st v) = cs_avail_out st.
Proof. intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_adler : forall m1 m X v a, DI m1 m X -> a = strm + 96 -> 0 <= v < 2 ^ 64 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_strm X (cset_adler (ds_strm X) v)).
Proof.
  intros m1 m X v a HDI -> Hv. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_adler_io (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_adler s6u_segs m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition HREGS (R : bvmap 5 word) : Prop :=
  getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 9 = zw strm /\ getr R 18 = zw flush.

Lemma HREGS_via : forall R R' L,
  HREGS R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  forallb (fun r : reg => negb (reg_in r L)) [8; 2; 9; 18]%bv = true ->
  HREGS R'.
Proof.
  intros R R' L (A8 & A2 & A9 & A18) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X8 & X2 & X9 & X18 & _).
  unfold HREGS. rewrite !Hfr by assumption. repeat split; assumption.
Qed.

(* [comment removed for export] *)
Definition HPINS : list (Z * expr) :=
  [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat)].
Definition dVB : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (35%nat, 2 ^ 63)].

(* [comment removed for export] *)
Definition FRM (m : word -> option byte) (regs0 : bvmap 5 word) : Prop :=
  cell s6u_segs m (SP + 56) 8 (bv_unsigned (getr regs0 1))
  /\ cell s6u_segs m (SP + 48) 8 (bv_unsigned (getr regs0 8))
  /\ cell s6u_segs m (SP + 40) 8 (bv_unsigned (getr regs0 9))
  /\ cell s6u_segs m (SP + 32) 8 (bv_unsigned (getr regs0 18))
  /\ cell s6u_segs m (SP + 24) 8 (bv_unsigned (getr regs0 19))
  /\ cell s6u_segs m (SP + 16) 8 (bv_unsigned (getr regs0 20))
  /\ cell s6u_segs m (SP + 8) 8 (bv_unsigned (getr regs0 21)).
(* 1.4 UBSan (      ): deflate no longer uses or saves s6 (1.3.1 saved it at 0(sp)); the 64-byte frame is unchanged *)

Lemma FRM_keep : forall m1 m X regs0, DI m1 m X -> FRM m1 regs0 -> FRM m regs0.
Proof.
  intros m1 m X regs0 HDI (C1 & C8 & C9 & C18 & C19 & C20 & C21). unfold FRM.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
  repeat split; (eapply (top_keep _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | eassumption | unfold DEFL_FR6u; lia | unfold DEFL_FR6u; cbn; lia]).
Qed.

(* [comment removed for export] *)
Lemma img_DI : forall m1 m X lo hi, DI m1 m X -> rom_clear m1 lo hi -> AddrU.img_lo <= lo -> hi <= AddrU.img_hi -> rom_clear m lo hi.
Proof.
  intros m1 m X lo hi (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & HAG & _) & (_ & _ & _ & _ & Eout & Hao & Hol)) & _) HR Hlo Hhi x Hx.
  rewrite (HAG x); [apply HR; exact Hx|]. intros Hin.
  exact (GDo_img _ _ _ _ _ _ _ _ _ _ _ HH _ _ Hin ltac:(lia) ltac:(unfold IMG6U_LO, IMG6U_HI; lia)).
Qed.


(* [comment removed for export] *)
Lemma frame_img : sp - 528 + 528 <= AddrU.img_lo \/ AddrU.img_hi <= sp - 528.
Proof.
  pose proof (zrh_img _ _ _ _ _ _ _ HL) as HI.
  destruct (Z_le_gt_dec (sp - 528 + 528) AddrU.img_lo) as [A|A]; [left; exact A|].
  destruct (Z_le_gt_dec AddrU.img_hi (sp - 528)) as [B|B]; [right; exact B|].
  exfalso. apply (HI (Z.max (sp - 528) AddrU.img_lo)).
  - unfold ZRF, DEFL_K6u. cbn [in_franges]. left. lia.
  - unfold IMG6U_LO, IMG6U_HI. lia.
Qed.

(* [comment removed for export] *)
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
            | apply even_plus_shl1; [assumption | lia | lia]
            | change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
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
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfCu fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Ltac run fuel dirs rds vbx pvx := run_gen HPINS fuel dirs rds vbx pvx.


(*                SPEED edition (             ,           ; proof-only,     ): the open-assert method (as this family's
   Lmatch6u_run speed edition          / BuildTree6u_5): symex_open = E1/SymEx2Tac.symex word for word (its `run` written
   as E1.SymEx2.run, the same constant, so that no later import can shadow it), except that its five side-condition
   asserts (scs, pins, vb, fb, sok) are left OPEN as goals 1-5 (the main branch, symex_sound with R HR Hfr Hms, is
   finished in the same sentence, goal 6); ob_sc .. ob_sok = the tactics symex runs in those branches, word for word, then
   run_gen's tail on their leftovers (ob_tail); run_open / runT_open = run_gen HPINS / HPINST over symex_open. The engine
   is unchanged. *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                          ss1 scs
                          ltac:(vm_compute; reflexivity)
                          ltac:(reflexivity)
                          ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                          Hsc Hpins Hvb Hfb Hsok)
                as (R & HR & Hfr & Hinv & Hms);
              clear Hsc Hpins Hvb Hfb Hsok;
              let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
              change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
              symex_cbn_in Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.
(* run_gen's tail, on one leftover goal *)
Local Ltac ob_tail :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac ob_sc :=
  (unfold scs_denot;
   repeat first [ apply Forall_nil | apply Forall_cons ];
   symex_cbn; symex_auto); ob_tail.
Local Ltac ob_pins :=
  (cbn [pins_ok];
   repeat match goal with
          | |- context [reg_of_nat (Z.to_nat ?z)] =>
              let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
              change (reg_of_nat (Z.to_nat z)) with n
          end;
   symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
Local Ltac ob_vb :=
  (cbn [vb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
Local Ltac ob_fb :=
  (cbn [fb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I;
   try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto); ob_tail.
Local Ltac ob_sok :=
  (cbn [rg_goals];
   repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
(* the three heavy asserts one side condition per sentence: ob_X_pre = ob_X's splitting part, ob_X_one = the rest of ob_X
   on one resulting goal (the same tactics, in the same order: ob_X = ob_X_pre; ob_X_one) *)
Local Ltac ob_sc_pre := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac ob_sc_one := (symex_cbn; symex_auto); ob_tail.
Local Ltac ob_sok_pre := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end.
Local Ltac ob_sok_one :=
  (try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
Local Ltac ob_fb_pre := cbn [fb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac ob_fb_one :=
  (try exact I;
   try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto); ob_tail.
(* a goal that ob_X_one leaves open (a       showed it): ob_X_one's closers are all `try solve` and change nothing when
   they fail, so its leftover is the goal after ob_X_one's other steps; ob_X_left takes only those steps *)
Local Ltac ob_sc_left := symex_cbn.
Local Ltac ob_sok_left :=
  try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]).
Local Ltac ob_fb_left := idtac.  (* every step of ob_fb_one is a `try` that failed on a left goal *)
(* this text's run_gen over symex_open (its own pins / dVB / pv / F0 arguments); goals 1-5 = the five asserts, goal 6 =
   the run goal *)
Local Ltac run_open_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs dfCu fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.

(* [comment removed for export] *)
Ltac open_di HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped, DEFL_K6u in MF;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let PS := fresh "PS" in let Pstrm := fresh "Pstrm" in let Pin := fresh "Pin" in let Pza := fresh "Pza" in let Pzf := fresh "Pzf" in
  pose proof (dpu_S _ _ _ HP) as PS; pose proof (dpu_strm _ _ _ HP) as Pstrm; pose proof (dpu_in _ _ _ HP) as Pin;
  pose proof (dpu_za _ _ _ HP) as Pza; pose proof (dpu_zf _ _ _ HP) as Pzf;
  let FRI := fresh "FRI" in pose proof frame_img as FRI;
  let US8 := fresh "US8" in let UST8 := fresh "UST8" in let UPB1 := fresh "UPB1" in let UO := fresh "UO" in
  pose proof (zrh_S8 _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_strm8 _ _ _ _ _ _ _ HL) as UST8;
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1; pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO;
  unfold DEFL_FR6u in MF, Hsp.

Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE, DEFL_K6u in H.

Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in
  pose proof HRG as (P8 & P2 & P9 & P18).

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
          | H1 : DeflKit6u.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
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
              | KFrame => pose proof (DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(unfold DEFL_K6u; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; unfold DEFL_FR6u; lia)) as H2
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
      | H1 : DeflKit6u.DI _ _ _ _ _ _ _ _ _ M1 M1 ?X |- _ =>
          let H2 := fresh "HDT" in
          pose proof (DI_st_top _ _ _ _ _ _ _ _ _ _ _ HH M1 X a bs H1 ltac:(unfold DEFL_FR6u; lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          clear H1
      end
  | _ => let H := fresh "HDT" in pose proof HDI as H
  end.

(* [comment removed for export] *)
Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); first [reflexivity | assumption | symmetry; assumption] end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | symmetry; assumption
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
Ltac the_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.

(* [comment removed for export] *)
Ltac sc_cell Hsc lem C := pose proof (lem _ _ _ _ Hsc) as C.
Ltac zs_cell Zs lem C := pose proof (lem s6u_segs _ _ _ _ _ Zs) as C.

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

(* [comment removed for export] *)
Definition dstat_live (st : Z) : Prop := st = 42 \/ st = 113 \/ st = 666.

(* [comment removed for export] *)
Lemma mask_cell : forall m, rom_clear m AddrU.img_lo AddrU.a___init_ssp_1 -> cell s6u_segs m (0 + AddrU.a_deflateEnd_1) 8 0x100400400011001.
Proof.
  intros m HR. unfold cell.
  rewrite (rdn_ext s6u_segs 8 m (fun _ => None) (zw (0 + AddrU.a_deflateEnd_1))); [| rewrite u_zw_small by lia; lia |].
  - match goal with |- ?l = _ => let v := eval vm_compute in l in transitivity v; [vm_compute; reflexivity|] end. f_equal. apply bytes_eq_of_unsigned'. vm_compute. reflexivity.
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
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_deflate) : word) mem s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0x84)) : word) M s6u_rom)
    /\ DI M M ds /\ FRM M regs /\ rom_clear M AddrU.img_lo AddrU.a___init_ssp_1
    /\ getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 10 = zw strm /\ getr R 11 = zw flush
    /\ getr R 13 = zw (ds_status ds) /\ getr R 12 = zw (2 ^ 64 - 2) /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r [2; 8; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r)
    /\ agree_out [(sp - 64, 64)] mem M.
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6u_1 ()) [] "#8&\p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>g003Lg004kS1?p,2dsO1O1g006KS1@Q1=g006eS1Af1g007lS1BQ!tN$8OS1C!t<$!ta$DO1S1Eg008mS1Fg009IS1GQ15Q1EO2dO3O2g009lS1Hg00;6S1Ip,1p!tw%JO3Q!t;$Q1Af2Q!t1$Q1CQ11!t+&KO1S1LQ1FQ!sz&L!sz&Q1Hp,5flushO1!sl/3!sl-!v0,M!si-M!si$S1N!sl&2sp!si14!si-3O1!sa-!s7%!sf&OO2p,2raO3g00<Bp,3ROMp,3memp,1Sp,1pp,2zp!v{$!t{'!sX$!tB$g00=VS1Pg00>kS1Qp,2HHO<g00@AS1R!suC2spQ1PQ1Q!sI'!s+%2dsO<S1Sf0Q1Sg00APS1Tg00Akg00C2S1U!v8'!s%+1!y`71!s/11!vh+VO1S1WO1!s$'S1X!s,%YO1S1Z!s?,!s<%[!t=71Q!sO5\!tf:1Q1Y!sR1O1S1]g00DD!v6=O6S1^!v[1g00ESS1_g00F0S1`!{Z&!tE$!|?$aO2S1b!vg/;S1cQ!v]$GU!wVXg00HdS1d!t:&g00JDS1e!s5,KbS1f!s5,M@S1g!}C'?S1hQ1TQ1@g00N^S1ig00O<S1j!u1+!s0'O3S1k!sR%Q!sM$P\S1l!sM+l!sM-m!sJ%Q!uw-`!sE-nO2S1oO2S1pO2S1qg00R?S1rQ1>!s%$r!~x%RYS1sQ!#46%8!wZ%tO1S1upB1000S1vQ1v!vZ%S;S1wQ1Ug00TDS1xp,2fxf:!|s$<!xd-1!y5-1!s5@!zI&yO1S1z!y',{!y>3!s=%|Q1FO3S1}!wZ+UKS1~O5Q!tZ'1!tZ4!tH8!t-920!t-%21f0Q1~O5S22O3!wS$!}{Mf0f0!}s'23!vV%V\S24f0f:O2!s7%X4S25f0!|74!s%5;!tj'6!t{37O1S28!|z=!s+%XO!u`89O3S2:!y~'=Q1A!vY&!#5q$8O1S2;!v+&<!#6\%1S!yo$2=!s]9M!sU&>!sU$g00YBS2?!v8&C!u@$S2@O2S2AO1S2BO3S2C!sq9E!sq&DO2Q1JO3S2E!sO9L!sO&F!#9=3S2G!uT<WO1!s^&HO2S2IQ1HQ!#<$,O3S2J!sc<2Q1VO1S2KO1S2!tN'M!tN$Q2?g00Y_S2NQ1MQ!uc%OQ1MO2O1S2PO3S2Q!t#<3!td+R!#:,'S2S!sV$6Q15O1S2!#3I%Z<S2Ug00Z\S2Vf0g00[iS2WQ2TQ2>Q!s/&<!s/'M!s/'H!s/&!tB,z!tB&!s?41Q!}J$2X!sG&g00\IS2YQ2TO1O3!s$,S2ZO2g00\iS2[O3S2\!#=W,f1O2S2]Q1Af<f1O2O3!#3Z$i201rpB1120g00]IS2^Q2Wg00^VS2_Q1iQ1iO2S2`g00_6S2a!s9%Q2AQ2@O4Q2YQ2`O1S2bO3S2c!}L%f0O3S2dO2!s$9i211MpB0121O2i221R!s3$2O2f0Q1cQ1q!w0$hQ1pQ!#5{/!#5U%Q1wQ1U!#3o'>Q!#44&Q1~O5Q!#30&!~Q$Q!~L$!{o$TQ!|u%!|D%!{W%!{4%!z_%!z$%!y,%!x[%2TQ!vc+!vZ%@!vZ/!vU%Q!u_=!uZ'!uU/!uL%TQ1kQ1o!uUGB!uUEB!uUkD!uUd!uL%TQ1mQ1n!uUGF!uUEF!uUkH!uUdmQ1ng00_V!u9$[Q1\Q1]Q!#AL2Q!#A$/f=O<!#9b$`a!s]/!#:`3dsO8S2e!sR%b2Q1U!sI/2dsO4S2f!sE%cBS2!#@c&!s8%d_!sW/p!sW+h!v&$^!ts-3memO3S2i!s_%enS2j!t8,g00g8O3S2k!s_$j!#=w'hFS2l!#K,$Q1!~M$m!#@F$iYS2n!w/$u!~^+1g00j2S2oQ1tO1S2pO3O1Q!sM21O1Q!s@%S2q!#4>&31x!wa$3S2rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2x!y,&eQ2x!z$GK!z$EK!z$kM!z$c!uL&TQ2fQ2w!uUGO!uUEO!uUkQ!uUd!uL%TQ!{',2v!u\GS!u\ES!u\kU!u\d!uS0TQ2hQ2u!u\GW!u\EW!u\kY!u\d!uL%TQ2iQ2t!uUG[!uUE[!uUk]!uUd!uL%TQ2kQ2s!uUG_!uUE_!uUka!uUd!uL%TQ2mQ2r!uUGc!uUEc!uUke!uUdmQ2rfVQ1h!#;3$jTS2y!#;o'g00k]S2z!#:t&!#Ir$g00lkS2{g00mJS2|!s8$miS2}Q1iQ!#Vw'O2S2~g00oAS30!s@331O7S3!u|%!t>/10YS33!t>'MQ2{!s%$|O1O1S34Q!t2&e!sp-5Q!t,&!s;/6O7S37!t,51eS38!t,,!sx,f!sc-9!sx'!s;/:O7S3;!vD$131!sz+Q!#b9&!#Si%1SQ!#YD+6S3!#@i$14B!#?d,2zp!sK-4S3=!sK%5Q!sH93S3>!sH%6k!#[YW!sr-<S3?g018>!s7$!wZ,!v],!um,!s]-5S3@O2S3AO2S3BO2S3CO2S3DO2S3EO2S3F!|%Gh!|%Eh!|%kj!|%c32Q3FQ1TQ37Q3E!uUGl!uUEl!uUkn!uUd!uL%TQ3;Q3D!uUGp!uUEp!uUkr!uUd!uL%TQ3<Q3C!uUGt!uUEt!uUkv!uUd!uL%TQ3=Q3B!uUGx!uUEx!uUkz!uUd!uL%TQ3>Q3A!uUG|!uUE|!uUk~!uUd!uL%TQ3?Q3@!uUFp+01A!uXD!sL$!u[jp+01C!u^d?!#:U$9NS3G!u2%O1Q1T!#:c-!s7$Q2^g01:c!#:p?!#:,,8!#:|-O3S3H!sk$!#T;%Q!#fK'PO2Q1PO3S3IQ2rO2S3JO2S3KO2S3L!wAME!wAHE!wAnG!wA`!s]%f0Q!w<-3L!w?53K!uzMI!uzHI!uznK!uzh!ui51TQ3HQ3J!urMM!urHM!urnO!xnj!u^$1TQ!{f$!ugMQ!ugHQ!ugnS!ugj!u^&f0!uc$!#z;%Q2~Q1_Q1M!#z\,2S3MO3S3N!sL,35!#z|/3O!sA-9!#zp/3P!sA%g01<3g01=G!#4K,1S3QQ3QO3S3R!sh+g01>fS3Sg01?CS3Tg01?cS3U!sA%@C!sf/O2S3VO1S3Wg01Ad!t%1XO2S3YQ3YO3S3Z!#6^$CGS3[g01CcS3\Q!sI%]Q3[Q3WQ3WO2S3^O2S3_O2S3`O2S3aO2S3bO2S3c!y$JV!y$HV!y$nX!#9tcNQ3cQ1TQ3OQ3b!u^JZ!u^HZ!u^n\!u^d!uU%TQ3PQ3a!u^J^!u^H^!u^n`!u^d!uU%TQ3RQ3`!u^Jb!u^Hb!u^nd!u^d!uU%TQ3ZQ3_!u^Jf!u^Hf!u^nh!u^d!uU%TQ3]Q3^!u^Jj!u^Hj!u^nl!u^d]Q3^g01DAS3d!#:+&i!#]/-Q!#_I2!#^3&f0Q31O7i241z!sx$4frQ3MfEO6!sfHQ3M!sg$Q!tG%35!tG3!#_R-34f0Q36O7!t8&o!#;T+fB!t?2!s^1!sO,!sf$!t<'9!t<48!t<3:!t<+l!#<O+f?!t<3!#`A0!$8t+3:O7g01D]!$@WR!#^b&2HHO<!z#$TQ3[Q1P!$B9$2Q3[!sN%!$/G$!$,?%1Q2!$>w$3eO1S3fO2S3gO2S3hO2S3i!sn,3\p,1SO2S3j!s5$S!#aO$!$4o@K!$4o73kO2Q!t4%lO2S3m!t4%g01F6S3nQ3\!xl+!u,$Q3S!x},3M!sc&O2S3o!tn/!x0+!s[+!xA+!s[0p!s[18!s[3!w`+!#B=$!#AZ'2!sj-q!sj0!#{k&!t|,!#{|,!s[,r!s[0!$HO'2S3s!s^&!s:'!vv1z!vT%tO1S3uO1S3vO2S3w!va&xO2S3y!t%/g01FRS3z!yD$!uP/!s8'Q3YO2S3{!th+|!sb/G^S3}!sb+S3~Q3n!se$!s;'!#h/%3Q!v1/40O2S41O2S4!s5$3O2S44O2S45O2S46O2S47!#4r$3iQ47!#5sH22!#5sF22!#5sl24!#5sc!uU%TQ3mQ46!u^J6!u^H6!u^n8!u^d!uU%TQ3oQ45!u^J:!u^H:!u^n<!u^d!uU%TQ3pQ44!u^J>!u^H>!u^n!$9_c!uU&TQ3qQ43!u^JB!u^HB!u^n!$9hc!uU&TQ3rQ42!u^JF!u^HF!u^n!$9qc!uU&TQ3yQ41!u^JJ!u^HJ!u^nL!u^d!uU%TQ3|Q40!u^JN!u^HN!u^nP!u^d|Q40g01Hi!#DIc!#CV%!$N0%2S48Q3[!s6'Q1C!$a,$49O2S4:O2!~G&h!sa$!#y:$!w'HT!w'HT!w'nV!w'd!#{iRp+02X!u^HX!u^nZ!u^d!#{rRp+02\!u^H\!u^n^!u^d!#{{Rp+02`!u^H`!u^nb!u^d!#|+Rp+02d!u^Hd!u^nf!u^d!#|5Rp+02h!u^Hh!u^n!$0yd!#|>U2l!u^Hl!u^n!$1&d?!u[$!#w{/!ufK30!ufG30!ufm32!uf`!s]%f!#zcn34!uzH4!uzn6!uzh!#zce38!urH8!urn:!xnj!#zcX3<!ugH<!ugn>!ugj!u^&g01J?S4;!#F@]!$G#&!s%$34O1S4<O1S4=O1S4>O1S4?g01KTS4@g01L?S4AQ4?!sV&4?O1S4BO1S4CO2Q3nQ1C!$m&$4DQ2;O2S4Eg01LWS4Fg01M<S4GQ1iQ4AQ3TQ3ng01M[S4HQ4?Q4Dg01N=S4I!sH$DO2S4JQ4CQ2;Q!s:%!sw%KO<g01NWQ3!t6$L!#bW&WO2S4Mg01O<S4NQ1MQ3fO2S4OQ!#d2$1MO2S4P!sU'f!t~%3\Q3g!vx'S4Q!s/'R!#b5&!s\$Sg01OdS4Tg01P@S4U!t,%f1O3pB0000i252Ha!wn$5S4VQ4SQ4!#dA'!t-+!x_$5S4Wf1Q4Ig01PdS4Xg01QJ!t:'O2Q4PeS4YO1S4ZQ4QQ2Yg01QkS4[O1g01RWS4\Q!s3&S7S4]Q1i!s3%US4^!s3'T3S4_g01TWS4`!s;'UBS4ag01UaS4bQ4bg01VAS4cg01VaS4d!$#Q$WLS4e!wJ,fg01WoS4gQ!s<%!wL%hO4g01XVS4iO7g01Y6Q!t6&Q4cO2S4jg01YXf0f2Q4IQ2Ug01ZJS4kO2S4lQ1@!s9&jf0f!uk$kO3dg01[VQ1iQ3\f1O3O4S4mi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q4Ef0i297__arith!s<$9i2:7__sat13!s7$:i2;!s7&2!s7$;!s='<4cstr!s4$<O4O>!$eV,1\5S4nQ1i!vE%\RS4oQ2`Q!|/$\nQ1P!$gN%sp!}61O6S4pQ!$qp'3\Q3\O4S4qO4S4rO3g01^@S4s!sF&4rO3O3Q1=Q!#Pi$!#i<&g01^]S4tQ1<f0O2S4u!{%%4uQ3wO2O2S4vf4f1f2f1!sG%wO2i2=2Hx!zW$=!s+$!t#$4vQ2q!zL$=!s+$3Q!#3J`4BQ4@Q4A!s/$!~h-yO1S4x!yI&yQ4FQ!~^1Q4!sb%x!~@&4xO2!~Q'KO<Q4LQ4MQ4OQ4RQ4VQ4WQ!{z'!{h$Q!{p&Q!{k&Q!{f&Q4_!zL,aQ!{R$Q4cQ!{H$!{,&!t9%gQ4hO4Q4iO7Q4jQ4m!y}%!yq%!yh'yf0!y]%!y;%!yG/!y?6Q!y:'Q!y5&BQ4pQ!x[%zO3Q!xV,z!xV1!#mf+!xH/{!xH%{f6f1Q4w!#8[%!x:/{!x:2g01_G!x03HPO4!#5F$!#s~$g01`Y!sK=!#p],g01an!sP9~g01cA!sB81!xM$3\g01dTS4|!#og+4}!uQ$!s8'Q2OO2S4~!t7$ec!ssCg6S50!ss,51Q3nQ!s8+!ss%52!ss$hDg01ibS53!#sM&!%&`,!#vd19!#vP/54O2S55Q54O2Q28!#rP$1!%,vC!s%$3u!#wK6!t#'6Q55O!tm%j<Q1P!|}/!#3>3p,2HLO8Q1!$8,%kRS57p,1S!|_%58Q3\O3g01l2!sqPQ57!#uq+!sq%9!sq'mK!sqK!#yP%l!y>-nb!scQ!#vR,g0207!#41Rp,2HFO:S5:Q25!}4&28Q29O3g021NS5;!#BV%LQ1!y0$<!$J'$!#=/$4tQ1<Q5<O2S5=!}$%5=!yY$O2Q!sa+M!%+9%2;!%A%+2;!%BO%S5>!sx6>O2S5?!sx&?!sx4N!%,307O1S5@O1S5A!t0,5A!t0+B!t06BO2S5!#6g%5C!t04O!%0s/!t'%DO1S5E!t0-!%E_&S5F!t06FO2S5G!t0&G!t04P!u:0!t0%HO1S5I!t0-I!t0+J!t06JO2S5K!t0&K!t04Q!%3/0!u5$LO1S5!%F4,5M!t0+N!t06NO2S5O!t0&O!t04R!wN1!t0$PO1S5Q!t0-Q!t0+R!t06RO2S5S!t0&S!t04S!u:1K!~c%T!t,-T!t,+U!t,6UO2S5V!t,&V!t,&g022Z!$gEGp+02PO7g023jS5W!$/U,!$%R,2@O2S5XQ4C!#7;+O5g0252!t3LQO7Q!t-;!#66'5D!#5\&YO2S5ZQ4C!#7`+!t@$6A!t@LR!t@A3tO1S5[O2S5\Q4Cp,1S!t0$7P!#3d3ds!#OK$5!sv2!tB$3\O2S5]Q4C!#;X+5!$4+%5]!s+$!s[,f0!sN1pB0124f0p,1Sg028aS5^!tX$1O6!s^/!t8$!s`0g029B!tx:>!tx9!#7n$_Q4=!%<n,5g02:!sO'5:O2!vR33\!#:v9!%Ch'!s8/8!#:q6`!s3/aO2S5b!uC$C!sh42!t7:!s28!s%M!t4I!%C{2!s$uS5cO5Q4IQ1=!~]&[Q2>O2S5dO2!#U_%!s>'1NO2Q5dO3g02<3S5e!sC$!%S}&!s3$@Q1=f0Q1HQ3S!%=D%2S5fO1S5gO3i2>1b!yw$>g02<QQ1i!si%!sl'Q5f!#G{%1=!#Q4$Q1HO2!#Gy$g02<nS5h!#>E2iQ!$5R%\!s7&!$9S$\Q59!#Qz,000S5kQ5h!z7-lQ3jQ!sU,8!sU3m!#I<0!%C[+5nQ!#TC'2@!#TC'2O!#TC'5o!s/'p!#S^%!#T-$2@!#T-+!#T$%5q!#T$/!sk,!#T$%5rQ4ZQ5of4Q4YO1S5sQ4!vY$!#Jo1g02=_S5tQ1if1O2S5u!#JyGg02>=S5v!w<$3O2S5wg02>`S5xg02?GS5y!sL%?jS5zQ1iQ5w!#S\&!v&${O3S5|Q!s-%}!#K_Ai2?4__x1!ur$?!tB$@Q1if0!#Fj$f0!s{&~!s-%60O3!u}$?f0!y~&!#R{&@!#Rj$!t,&@i2A!s7&4!s7$Ai2B!s7&!#SE$B!s='C!s=&5!s7$C!se'D!s=&!tw%Di2E!s7&8!s7$E!#ML%8!{u&\!|5$p+03XO6!|70\!|7&g!|7$@MS61!#^%_|!$F5'!#Qe$!s7,!z7+1!%]d&S62!#Qg82|Q3\!|j&3\O2S63!s}+!sd&!}0'!sr,4!#R+'5iQ5kQ5lQ!{z25nQ5pQ5qQ!zc'Q!z\%!#RJe!tt%5Q!#Zb'!tg-6!#R]B62!#R]/@!xj%!xv/!xk/!x`%!xU04!w3'!vB&2{Q4CO1S67!#V#+3O1Q5AO2S68!w;:!w#264Q67Q5A!w0&!sb%9!w'~!w'>66!vx,!tW%:!vsD8!vscO@g02AbS6;!#Vf%2|g02Bo!#\u?6<!#W/$6=!s['!vu&!s?&O2Q!|pd4?!|k,4?!|f+4DO2S6>!|a?63!#g-$Q4J!x7~!x7?!|1%f!x+D>!{yj4?Q!{l'4D!yR&?!#^e9!v8&!{]&!{R~!{R@4fQ4gQ!{GF?!{GeQ6;Q!zh+4?!zc-5!%nV$i!#Fi+!#RI&PO1O1S6@O3S6A!sN;1Q3t!sN%BO3S6C!ss:!$S?+1Q5L!#Cq/6DO3S6EO2S6!$6|I3!$a^G3!$a^m3!$a^`p+03^Q6AQ5e!|&$!vA%!uaH!$//6S6G!ud5dO2S6H!ugE!uO&IQ1Hf2O1O3S6I!uyH!$/G>S6J!u|FB0124!#OX%!y7-!#O_/Q5_Q4=f0!#OY&S6Kf7Q6@f0!#OO0!sN%Q6@O5g02DHS6Lg02DiS6Mg02F7S6N!sR+g02GCS6O!y'$g02HMQ1iQ2WQ1i!#HE$WQ!%`T%!s9%!$>k%!s=%!#IM+!s5$!#eC,!s6$!#d^,Y!~G$!%bd/6Pg02HjS6QO3S6Rg02J7S6Sg02K@S6TO4S6UO3S6Vg02LJS6WQ2[g02MXS6Xg02NJS6Y!#yL/!s%e67O1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fO1S6gO1S6hO1S6iO1S6jO1S6kO1S6lO1S6mO1S6nO1S6oO1S6pO1S6qO1S6rO1S6sO1S6tg02OXS6uQ3\O1O4S6vQ2WQ6MQ6WQ4kQ!uw$PfS6w!#R^&!%qK$6xQ6tO2S6yQ!sb-z!sb%g02R4S6{g02SBS6|Q6tQ5!#h>,5LO1S6}!so%~O3S70Q6|Q6YQ!tm$71Q2;Q2@O3S72O2S73!s}+TNS74Q6tQ2@Q4CQ!w]%!u@$75O1S76O4S77!u8,2[Q6XQ76!ts-78!sE&!so%5Y!so,!sj%9O1S7:O4S7;!so4:!so/<!so1[!so&!w-$7=O4S7>!sg4=!sg/?!w12Q6wQ6xQ7=O2S7@!sP/A!sP'{Q6|Q7=Q3\Q2LO3S7BQ!vB%C!t[,!sE%4CQ6tO4S7D!tS/g02U\Q6t!sB&E!s\02;!~'$uQ6@O1S7FO4S7G!tr/g02VNS7HQ6uQ5[O1S7IQ6u!#Xh31!s%~!s%h3eO1!s$~!s$2S7J!s51KO4S7L!y24F!wA$DO1S7MO4S7N!y537FQ!w[%OQ2YQ6MO1O3S7PO3S7QO3S7RO3S7SO3S7TO3S7UO3S7VO3S7WO3S7XO3S7YO3S7ZO3S7[O3S7\O3S7]O3S7^O3S7_!#B_Y!#Vn4Q!#V_+g02W@S7`!#Bb8!#F<D5w!#By%S7aQ2oQ4b!sz%dS7b!szU5wQ5xQ65!sz&O6S7cO8!#C|:!#W0$S7!$qS$nQ3\f0O2S7e!#W@%1!#sl%2XHS7f!#Zt%7g!#=4,?S7hf0!#:^'fYO2!#Dt^!%h~&ig02XeS7iQ6U!#70$7jQ!s4&!#3=%2S7kO3O1eQ!#<s,!sG$vO4eQ6L!yr$VQ6zQ7^fI!#Da%!sj&yO2Q7kO3!sc5z!sc073Q7]!yLN!#~g$!#]34Yo!wc$tQ1if2O2f!#I;'O4S7l!#I@'!y\9g02ZMS7m!x|Vy!s+$!#]P$!#]|$!&8[%2S7n!#R`&4O2S7oO3S7pQ7o!x^$[1S7q!zY/r!t7H!#^[&3vO2O3S7sQ7qQ7p!zK'7!{F'Q!uC^!t2'6~!t2%tQ7q!u_07n!#_v$7uQ4hO3S7v!#Lj'!t,E7u!sc&w!s}-!tA'5[O2S7xO3S7y!uJ+!|lCi2F4__x!#Eo$FS7!tr$1iQ!$$t,f1!wK&{!s-&|!}=%}!sH%f0!vo$S7~Q7{O2!#Me$!s@%1!u}$S8!#ay&2!#aq$8!#gF%82O!$tk&8!#s?%83!s^%!uB$84O2!#eH/?!s+$FS85!#bR%!~8,;O!#b&$9i2G!#aT$7!s7%Gi2H!s7&!#b]$Hi2I!s7&!#bF$Ii2J!s7&!v?%Ji2K!s7&!vJ%Ki2L!s7&!#bQ$L!~n&!vD+7j!ua$!s1$!}z$71O2S86!u_&7!u_,6!u_&8!s]&5[!#JH$!~J473!~J17Q7\g02[XS89!#Iy,!#vh0!s0,f=!#N$%!sB,!#fQ&!sK-0O3!#K&%8:!#9uv!#8]F!}~+!#8VA8;!u8+f0f!#hM'S8<f0!#yb,!#hU%!s+$!#80SS8=Q57!#LP-!%&,$_Q2;Q3T!#bH$8>O2S8?O2S8!x9$Ag02\hS8B!s^-8@Q4@Q!#|o+!$3x,8CQ!$3x/!sk%DO2S8EQ1TQ!sF3!tQ/!ye%FO2S8GO2S8HO2S8Ig02]KS8JQ8CQ8D!s+$Hg02^4S8K!s4$CQ4Ip-0Q8CO2O3Q4F!~D&3n!vk$!$7d%3!$?4'2^ZS8LQ3n!$=Q$O1i2M1y!sM$!&0w$3S8M!z47!$<#&!ue,Q8@Q8Gg02_8S8N!tF&!s%/2N!tR/!s192!s_'!t,$g02_^S8O!t|+`AS8PQ2N!t|&4O2i2N1m!sc$Ni2O1n!s1$OS8Q!vi$M!#jo&MO2S8RQ8?Q8FQ!tl81_!tlE1_!tl/Q!tg'Q8PQ1_!tb,!t]%!tX'S!x=%Q4KQ8>Q2;g02`eS8T!#`:%!s%%3TQ3T!tD:4G!#mK&Tf0O!#Vb&3S8U!$@A,S8VOBOBS8WO<O6S8X!~CO!z6$!z'%Y!#vT+8F!#e['8G!#vT'8Z!s/'[!#vT/8F!#vT38\!#vT/!sk,!#vT%8]Q4ZQ8ZQ5sQ5of7!#vZ$8^!#3sD!#@/;aJS8!#4787a!#4QC4gg02anS8`Q!#oi'!yP%aQ1<O3S8b!#?o&8c!#?+,!t@:!#HCB!#@h/8dQ8cO7S8e!#GMC8f!tg$TQ7eQ3nf0!$?c$8g!#a8$!w2$f1O2S8h!~6$!$1t%S8i!#GV/8j!#6K-fZ!#GW/E!#6SRi2P!#wQ%!sg%Pi2Q!s7%3!#fM$Q!#6u$O4O3O6O8Q1rQ4\!&2A$8kQ8!&ME'sQ8kO1S8lg02bQS8m!$1P,H!#<d&Op+03cQ6RQ6SQ6TO4S8n!#Hm$8oQ2@O2O1Q4CO4g02cWS8pQ8kf0O2S8qO3!#IN'd9S8rf0O1Q7iQ8nQ76O2O3O2i2R2bs!w2$R!#=D67!#=D08Q7[!#<?Xp-0!{MX!z-;7ag02e6!sB7f3O6S8sO7S8t!#F{+!#NPCi2S4__p!#~h$SS8u!u%&!z:$!yz%vQ!#NF0!s+$SS8wf0Q4~!yw-W!#C>&!yqS!yO%!#NP'!#BU&6!#MQ%!#N8578!wi1;Q7ZQ!#B&/!$8R0!s0,f<!#B&%!sB,1!#B&&!sK,!#B&,x!#B&Y8;Q8<f0!$9~,!#@\ayQ57!u+-!#?Q$zQ8B!s;0!#@9/!$L>-8{Q!$L>/!sf%|O2S8}Q1TQ!sF4GO2S8~O2S90Q8JQ8{Q8|!s+$~Q8K!s/${!#?q&{!#?qA8M!wQ7!#}7&0!#?G1Q!#;$%91!wAN8YQ8[Q8\Q!#9i0Q!#9b$8fQ8j!wS/!#V=1E!w[XP!s+$!#5N5!#5F-8lQ!#5948oQ5Y!#4s'Q!#4d+Q!#4_0:!#4_$!#4Y<;!{n1<Q7Y!zn[uQ!~1$52!vD-V!~1r:!~1><!uA1>Q7X!~11!$BM&p,1Sf;!}}%!$CE$!}w&!s?$!}q,92!}qa!$B/$!uv_S93Q!$S^%!|}$94Q8B!s5&!}_'jQ3n!sH-5O2S96!s@2GO2S97O2S98Q8JQ3jQ95!s+$7Q8K!sO$j!}A&3j!}AD!va'!}5%!u[$!}/39!}/l!#;Dn8d!#[aPkO2O3S9:Q7qQ!#Cw$8aQ10!#i'$3S9;!#Bx&9<!#Cq-!#B}D9=!v|$!#Bh&0O2S9>!#Y8+kO2S9?!%Ns$9@O2Q!#Bv19A!yr%!%[3%!yw-!#45~!#45:[!#45E=O2S9B!#48@>!}u1?Q7W!}5Z7dQ7h!vA%!#F31!#4/d!u@$C!#42;?!u;1AQ7VfJ!sh1@!#fO:7A!sc1CQ7U!#4S0!#\Q&!#}<$LO2S9D!$HQ&;O2S9E!#\J$5ff0!$#X'4S9F!#g>bQ!#fxC!#dV:!#eeB!|l%!#eOy2L!}x%G!t2$!#e3H!#d}%w!#ddK!s+$FS9H!vY&53Q!#d=$9?!#d35!w|%IQ!#cv&83f1!#c`99J!#c`%!{/$<!#<8/G!s+$H!s+$I!s+$J!s+$K!s+$!#bq']Q!$U,-!#c#&9C!tU$Q!#bi&!#b^$9CQ3\!#b^:C!zY1DQ7T!#<-1!#34Af1!#3'<!$V['!~~-!zy'K!#=Y-p!$W41!#fq+9!#Hc%!s@,!#Hb&!sI+!#=n,L!#Haa!u#+!#=saM!$ie/!#=V$NQ8B!s:/!#=}&sQ3n!sR3OO2S9P!sE7GO2S9QO2S9RQ8JQ3sQ9O!s+$QQ8K!sT$s!#>/&s!#HJD!w64!#^r&!u~'2S9S!#>A1T!#>A~!#>A{!#rf$!#=p,U!#=pQV!v6$TQ!#=f$7~!#=\%W!#=\5X!y`-p!%~~$!ye-!#=an!~f1!#=oF9B!~k%!}j<8o!#=d@D!#370EQ7SQ9S!#;P&jQ7j!#;H6E!s\1GQ7R!#I90!$:C%Q6@f0!$><0!s+$6@!~E,!$EY~!$EY;!t`&O2S9YQ5xQ9Y!$EdB!u/'Q6@O3!$Eo`Q57Q6@!#ne3=O1S9ZO2S9[O2S9\O2Q8BQ6@Q9\!#UC/!u,%]Q3n!sC%O2S9!&%:%!s<+!t&/1aO2S9_O2S9`O2S9aO2Q8JQ9]Q9^!s+$aQ8K!s/$]!#3r%9]!#3rD!v$$!#3f%!t`%bQ9\Q9`Q!#mH^!#l['8RQ9[Q9_!#lP_!#kw-9ZQ1aQ!#krM8UQ4=Q1a!#6B&aO2O<OBOBS9cO<O6!zvB!#kP$!w=%d!#kP+9_!#kP'9`!#kP'9e!s/'f!#kP/9_!#kP39g!#kP/!sk,!#kP%9h!|A99e!#7M%!|GC!#iy\!|S-!#Dy?YQ4g!#Ng/1:!#Ng$i!#E4+!}=<!{K5C!sf$S9jO2S9kO2O!$\\0!#N&~!#N&69BQ2;!#79$=!#N&>F!#[9BG!#6c0LQ7QQ4IQ4Xg02eZO2S9lQ3n!#Ku&IO2!s1'K!#DJ8L!sv1NQ7P!#6zy!$8uV!#7-$!#7?%DO2S9m!$9$'!#7;EDO3Q!$8^&!#7Da!#PY2FO2S9!w-+M!w}$!#Pa5N!v}1!$>p'Q9b!sv&9nQ9n!#<=6OO4eg02f@S9o!sf%O2O6!s$Cg02faS9p!sr0!$@O%vQ7_O3O4S9qeQ9qg02gnS9r!sB$!tK-8n!'33$6M!u#$!s/%!$A<&!$Ag'!$Ei'!$F<+!$Fa&!$G++!$GW&!$H2'!$HZ'!$I,+!$IU&!$J0+!$JX&!$K8&Q!$L@&Q6v!$BQ+!s$;S9s!s1,tf0O4Q!v,/8nQ9tO4S9ueQ9ug02iBS9v!wS$!$m4&dQ2!z&$wQ!'La$T!sD3!xk$x!':+29y!sQ6>O2S9zQ5gO3S9{Q4TO2S9|!$XT$bQ9vQ9yQ9|p+03a!s4${Q4Tf7Q1FO4O4!%9Y$!sx%9wQ1H!#ut+d!#ut-9}!#ut$9~O1!u#/!tr$Q7iQ9}Q6YQ6rO1S:0O2!sL2z!sL+g02i]Q71Q6uQ2@O1O2S:1!sV&4T!#Pn$S:2eQ:2eg02jkS:3Q9}!ub&WQ2_!#vz$l9S:4O2S:5!%E5%:4Q1EQ6tO4Q2WQ!s=0LQ:0!s=6MQ:1!'8U$:5!x]'S:6O3S:7eQ:7Q9vQ!#dV/1!%;NH!s%~!s%127O1!s$~1S:8O1S:9O2S::O2S:;!xA$!$zB'AO2S:<Q3nQ2AQ!sM%=O2S:>!sM&48!vX$!$Z~%4DO2S:?O2S:@!sn'!#QM0!si%!s|$B!sH&!$4O2!wI%:!'K$$:CO2S:!s}$E!sV'!#sl1!sI%FO2S:G!|%%:HO2S:IO2S:JO2S:KO2S:LQ9vQ3jQ::!#|w~!#|wL8dQ8sO7S:M!#Pl+d!#\XGSS:N!#|R+9>f!|p$OQ8h!#|R5:Pf0Q3l!#gS+!#qD`!vY~!vYNsQ9<O7S:Q!vY+!$1+D!#>?%!z?%R!#U4&:S!w9KT!w9+f1Q9@O2S:U!$/a$!sy%V!wC7Wf0Q3j!wCjO4Q9vQ:>Q:K!s/$<Q:=!wW~!wWN!#YG@o!$430:X!{_&Y!x+I!$4s%|!#C:&!wvJZ!|1,3[Q54f0O2S:[!|;%\!#56&?f!$JI%:]!#eX5SS:^f0Q3h!#e[$+01n!|N~!|N~!|N4!|>C!#^A/:_O7S:`!|{J|Q4gQ!|p+!wuKa!|m/3[f0!#^u$:bO2S:cQ3nQ:]!|x$!wk7df0!xS%!%2Y$2S:e!wxk!}'&@Q:JQ9vQ48Q:?!#LJY:NQ:Pf0Q4:!%$5'+01P!yh~!yh~!yhW!%]2%9O2!#rJ4!#7gFf!yjRf!yj4!tJ$2!#7]$4D!yc9gf0Q48!win!yY&BQ:IQ9vQ3sQ:A!yYb3x!#g^1!#=l~!#=l~!#=l1UO7S:h!y'+!#=4Li!#=4/WO2S:jQ!#=&8kf0Q3s!v^o!xO&EQ:HQ9vQ8CQ:D!vr~!vr8t!#DtUl!t=&8v!#Dj9m!$B>2Z!z#~!z#~!z#4!$Mp/!#DjLC!#4h+!w%Jn!zV/8g!#4&&:C!#4&8of0Q4}!w7m!zX&GQ4T!zX${Q:F!#4%ZlQ!x~$!$=3/Y!x~~!x~<Q:nQ!vH$51!tYmO4!#X}'!#Y',!#Rf%g02mGS:p!#Y,%e!#Y,-:qQ6pO2S:r!#kE$:rQ:!#9\$!#SO-:pQ:qQ6qO2S:s!sO&s!sO>rO2S:t!sO&tQ4D!sO;sO2S:!%p`%:u!sx=75O2S:v!sO&v!{2%!sO89O2S:w!sO&w!sO'!#ZW&!#Z]&xeQ:xeg02nQS:yQ:q!#ZX%4GQ1iO2S:zQ2a!#ox%6pQ:9O4S:{Q2WQ!s@0q!s@&|!s@4rQ4DO4S:}!s@4s!sZ&~!s@375Q:CO4S;0!s@49!s@&1Q2YQ:zO1S;2!#`~/;3O2S;4eQ;4Q1FQ4TeQ4TeS;5g02o`S;6!xj&f!xj/;7Q;2O2S;8eQ;8Q9vg030oS;!#zN,!s\%g!s\0:Q2ag032=S;;Q2UQ72Q2[O4S;<O4S;=Q1TQ!si/!sV$Q!sQ&0!sQ&>O4S;?!sQ@B!sQ&@O4S;A!sQ?6|Q71Q5[!%0w$;BQ4kO4S;!vP$D!s_E!#^s'2KO1S;EO1O1S;FQ5[O3S;G!st&HO4S;I!stH6}O1S;JQ;FO3S;K!sg&LO4S;M!sgE9jQ;JO3S;N!s_&OO4S;P!tHH;EO1S;QQ9jO3S;R!sg&SO4S;T!v#I9O1S;UQ;QO3S;V!sg&WO4S;X!sgE2;Q;UO3S;Y!s_&ZO4S;[!#]m$;\O2S;]O2S;^O2S;_O2S;`O2S;aO2S;bO2S;cO2Q9v!#wh&EO2S;dQ3[Q5f!$`O$;e!#<r~!#<r5!#U<Q!$<l$|!$zk$;!#Ig&S;g!#<_I;h!tx&!#U9'3SQ:]!$@k$;iO2S;j!#<g5;k!#U=/20O3S;l!#9F^S;m!w0~!w08!#TOJ}Q7qQ!$h4+;n!vzKo!vz'c!vz$!vw%@O2S;p!yt&q!vz7rf0Q!#T?+!vz%s!vz_!&%k%!xM'7iQ;:!${i$;t!xX&uO2S;!{n%SQ;t!%eS$!tr%wO2eg033IS;x!s_$2O2eQ2Up-0Q4s!}E&;<O3S;yg034TS;z!}j04n!sK0{O4Q!sp%;{O2n010!s#$20101eQ;=eQ9vQ;?Q;c!}P,5!~%$|!tn&!#j<'6~!tt+}!yT~!yT8M!}^O!%+A+!yQJ~!yQ'O!ux&84!#G$7<0!#R<4XO3S<!$A^_!vj~!vj8h!vjI!%1E$!}@+!vjJ<2!vj'jQ3[Q80!%lx2!vj+3!#RH4!vj$4!vj_!}386tO2S<5!%,U%!{=&<5!{7,O2e!|3&70!|}7>O3S<6Q!|x<!sF$7!|x+<7!|x6?!|x%AQ;b!$Jx1!$B'&9D!|l%<8!$J='<9!#rv%<8!#Z2b!#ps'l!#KQ`S<!#tQ~!#tQ6!#pWJ!$Re$!zoT;!zo'U!wK$I!zo<<!#p=/lO3S<=!vh_O4!$F72!#9,4=O2S<>!$Qo%!zx'>!$R=$!zx2B!zx7@O3S<?!zx=!sF$@!zx,@!zx6A!zx%DQ;aQ!$#x%!tt'2A!%9t$<AO2Q;eO2S<!&bq$[!#H~%2S<CQ!&JP%35^S<D!tW,1HQ<AO1S<E!$HS$4kO3S<FO2S<G!{TZ!#Z#n:XQ:_O7S<H!#]S+!z=:!#DiM7xO3S<I!#@m&<JQ;n!zjES<K!#31%:[Q:bO2S<L!wO0:]!wO&MO2S<NQ;q!{&1S<O!$Yc&+020O2S<P!zz_Q9vQ<CQ<!#ZNZ!$;PB!#:8@x!vq${!vc&!$;+;<C!$:p`S<Qg036^S<R!zt,<AQ4C!#Km~!#Km@<J!#5-JS!#K2+<N!#4~6TQ!#Jc`!#J`~!#J`^!|y$<I!#Nd$<U!#8cWV!#Jk2<MQ2;!#6s%!vk7WQ!#JT`Q4@g0383S<XQ2!&%_&CO!&L,'3!&2G&<Y!%tS+<XQ3TQ3[g038M!s]+!%}>,!&T>3!}^~!}^566Q7q!&TTE<Y!}^aO4S<ZQ!&T;'<AQ4uO2S<[Q!&T7%SQ<AQ8>O2S<\O2O2S<]p+02Jf1g038oS<^!sa-tQ1<f1O2S<_O2S<`Q3nQ<_Q<\O2S<a!#bt$!s<+!t%%2;!#bW%<bQ8JQ<`Q<a!sJ3!$T^-;O1S<cO2S<dO2Q8LQ<`O1!$V5@<_Q<_!$SY%!tg%eQ<\Q<d!$U?83S!$U?D!sJ$Q!%Bi73S!%Bi9<fQ<A!vE$!tX%AO2Q8>Q<cQ8VOBO<O6f0O4Q<b!#=W\!~{6!$qTD!#=0V<IQ7qQ7n!z]+!#9j?nQ4gQ<U!#~Z4!tIW!&98'7oO3S<g!tWT!#5;%g!sg&!|q'O7S<i!#5:G!z&'!#?'%SQ5~!#?$%jf1!#rg&3SQ<j!#3}%k!#kX&3[Q7{f!$$7%2Q7|!{`%l!#5l3Ff0!|\&<O2p,2spf:O3S<m!~J_i2T3Hx!#35$TS<n!z^&!&_;%O8!#p'2!#YX%!uQ%oO2Q;w!}y&!#En%Q!#Ei2oO1g039VS<pQ2?Q2@!$~A%S<q!#E{%!#HE%!#Gz0;BO4!#HN4CO3S<r!#HN<!sF$s!#HN+s!#HN5D!#HN$IQ;`!#HN5;FO2S<t!#8x$<A!%F%&<u!sO&!#i`$2S<v!uf:tO1S<w!#HQ-xO2S<y!#HQ~!#HQ2!#H2p!#{V$!v7%zO3S<!#DX&S<|!~qG!#>l+!#HgE}!s^$!#H\3!tL%~O2S=0!w`$M!w`&!#Hd/=1Q!#HVevQ<x!#=v~!#=v:<zQ7qQ7x!#=vCv!#HVa=2Q!#HQ/t!#HQ~!#HQD|!#DtI=3!#HQ+=0!#Dd5=4!#HQ~!#HQ~!#HQG{!#HQ$=5!#HQV=6!#HQ3~!#HQ?=7!#HQb!#Ds/t!#Ds$=8!#Ds,t!#Ds$=9O2O2S=:!#Ds%Q!#Dn+t!#B{$=;!#D&%=9O2S=!',]%!s<+!sr%!#Dd'==Q8JQ=;Q=<!sJ3<cO2S=>!#DT$=;O!#DTG<eQ=9Q=>!#DI_<f!tN$t!#Cp&t!#Cp8==!#Cp~!#Cpj{!#B?S=5!#Cp4!#B9];FO2S=?!#B9/=?!#B9$=@O2O2Q!#Ax6Q!#Ac`!s+$TS=A!#A\I!tt%B!#?2%o!#:P%Q1TQ!#>|:=BO1Q!#A_$5[!sf$O1S=C!#A_?G!#A_6HO3S=D!#A_<!sF$E!#A_'=E!#A_5I!#A_$MQ;_!#A_6JO2S=F!uS&t!#A_&=G!#A_&J!uv&H!ua:FO1S=I!#A_,=!sx$K!#A_~!#A_~!#A_'!u=$LO3S=M!#A_&=N!|`G!#A_N=OQ!#A_8!tL$PO2S=Q!w`$~!#A_7R!#A_e=HQ=J!#A_~!#A_:=LQ7qQ<z!#A_B=H!#A_bS!#A_/=F!#A_~!#A_C=N!#>&JT!#A_,Q!#=r6U!#A_~!#A_~!#A_F=M!#A_%V!#A_WW!#A_2=P!#A_@X!#A_n=F!#A_%Y!#A_+=F!#A_%Z!#6a$[!#A_3=F!#A_%\!#A_&ZO2S=]!#A_%\!#A;+=F!#A_,^Q8JQ=\Q=]!sJ3!#A_$_!#A_%\O!#A_KZQ=_!#A_b=F!u}$I!x;$F!#A_9^!#A_~!#A_i=M!#A_TV!#A_pJO2S=`!#A_0`!#A_%a!#A_~2TS=b!#A_J!tt$c!#?2$=B!#A_,!#>|;c!#A_';F!sf$O1S=d!#A_?K!#A_6LO3S=e!#A_<!sF$f!#A_+f!#A_5M!#A_$PQ;^!#A_59jO2S=g!uS&F!#A_'!'ns$[!$EX%2S=i!ua:gO1S=j!#A_-kO2S=l!#A_~!#A_~!#A_&!v7%mO3S=!|0'S=o!|`G!#A_OpQ!#A_7!tL%qO2S=r!w`$P!#A_7s!#A_fiQ=k!#A_~!#A_;mQ7qQ=L!#A_Ci!#A_bt!#A_0g!#A_~!#A_Do!#>&Ju!#A_,r!#=r6v!#A_~!#A_~!#A_Gn!#A_%w!#A_Wx!#A_3q!#A_@y!#A_og!#A_%z!#A_,g!#A_%!'OQ$=|!#A_4g!#A_%}!#A_&{O2S=~!#9d%}!#A;,g!#A_+>0Q8JQ=}Q=~!sJ3<cO2S>1!#A_%}O!#A_K{Q>1!#A_cg!u}$!#A_$g!#A_8>0!#A_~!#A_jn!#A_Tw!#A_o9jO2S>2!#A_/>2!#A_$>3!#A_~2TS>4!#A_I!tt%5!#?2%c!#A_-!#>|9>5!#A_+J!sf$O1S>6!#A_?N!#A_6OO3S>7!#A_<!sF$8!#A_'>8!#A_5P!#A_$TQ;]!#\@6QO2S>9!uS&g!#A_&>:!sO&!$_P$2S>;!ua:9O1S><!#A_,>=O2S>>!#\@~!#\@~!#\@'!v7$?O3S>@!#A_&>A!|`G!#A_N>BQ!#\@8!tL$CO2S>D!w`$q!#A_6>E!#A_e>;Q>=!#A_~!#A_:>?Q7qQ=m!#A_B>;!#A_a>F!#A_/>9!#A_~!#A_C>A!#>&I>G!#A_+>D!#=r5>H!#A_~!#A_~!#A_F>@!#A_$>I!#A_V>J!#A_2>C!#A_?>K!#A_n>9!#A_$>L!#A_+>9!#A_$>M!#6a$N!#A_3>9!#A_$>O!#@}%>MO2S>P!#9d$!s<+!sr%!#A_+QQ8JQ>OQ>P!sJ3!#A_$R!#A_$>OO!#A_J>MQ>R!#A_b>9!u}$I!x;$9!#A_9Q!#A_~!#A_i>@!#A_S>I!#\@pQO2S>S!#A_0!'Qr%>T!#A_~2TS>U!#\@J!tt$V!#?2$>5!#A_,!#>|;V!#A_'9j!sf$O1S>W!#A_?R!#A_6SO3S>X!#A_<!sF$Y!#A_+Y!#A_5T!#A_$XQ;\!#A_6UO2S>Z!uS&9!#A_'[!#A_&U!uv&\!ua:ZO1S>]!#A_-^O2S>_!#A_~!#A_~!#A_'!v7$`O3S>a!#A_'b!|`G!#A_OcQ!#A_8!tL$dO2S>e!w`$C!#A_7f!#A_f\Q>^!#A_~!#A_;`Q7qQ>?!#A_C\!#A_bg!#A_0Z!#A_~!#A_Db!#>&J!%#9,>e!#=r6i!#A_~!#A_~!#A_Ga!#A_%j!#A_Wk!#A_3d!#A_@l!#A_oZ!#A_%m!#A_,Z!#A_%n!#6a$o!#A_4Z!#A_%p!#A_&nO2S>q!#9d%p!#A;,Z!#A_,rQ8JQ>pQ>q!sJ3!#A_$s!#A_%pO!#A_KnQ>s!#A_cZ!u}$!#A_$Z!#A_9r!#A_~!#A_ja!#A_Tj!#A_pUO2S>t!#A_0!%,I%>u!#A_~2TS>v!#A_J!tt$w!#?2%V!#A_-!#>|:w!#\@+Q!sf$O1S>x!#A_?V!#A_6WO3S>y!#A_<!sF$z!#A_+z!#A_5X!#A_$[!%K:%1TQ!%9y$>Z!#AL'{!ui&!%;5$2S>|!uN99EO1S>}!#AL-~O2S?0!#AL~!#ALT;g!{_G!#@^N?1Q!#@^';j!v\$d!#@H6?2!#@Hf|Q>~!#@H~!#@H:4hQ7qQ>`!#@HC|!#@Ha?3!#@H/9EQ4CQ!%=7~!%=7`yQ1iQ;f!#=N$?4!#=NV?5!#=N2;i!#=N??6!#=Nn9E!#=N$?7!#=N+9E!#=N$?8!~c$?9!#=N39E!#=N$?:!#<l%?8O2S?;!#5S$!s<+!sr%!#=N'?<Q8JQ?:Q?;!sJ3<cO2S?=!#=N$?:O!#=NJ?8Q?=!#=Nb9E!u}$IQ1iQ9E!#=N8?<!#=N~!#=Ni;f!#=NS?4!#=No2;O2S?>!#=N/?>!s=&?!#=N~2TS?@!#=N=!%E:$>w!#=;-!#:k9;u!#=;+U!z}%1S?A!#=;?Y!#=;6ZO3S?B!#=;<!sF$C!#=;'?C!#=;5[e!%^,1!s$'g03:6S?D!t&0!%Zy$!t,$O2S?EQ;<Q2WQ?EQ;>!s/'@!s/'C!s/'H!s/'L!s/'O!s/'S!s/'W!s/'ZQ2YQ?E!&<B2S?F!s/'GO4S?HeQ?Hg03;ES?Ip,2fxQ1Ug03<WS?J!'e5879O1S?!,Cd/S?!ta$2UQ2[!s/&4k!s83!s/5!sJ5!s89YQ2UO1O3S?M!uD1!u?%NQ2WQ1sQ:4O1Q8pQ:4Q76O2S?O!s?6:O2S?P!s?6=O2S?Q!s?56tO2S?R!sX6FO2Q2Y!s<'O1S?S!te/TQ:6Q;3Q?Gp+03hQ6PQ6Q!%]K$Q1!,r>/g03=kS?UQ6uQ20O1S?VQ2W!tK$Y!+%<%!s4+!-+l'?W!s<&7!sE-4<O1S?X!s7-=O1S?Y!s7->O1S?Z!s7-?O1S?[!s7-BO1S?\!t+'=!s@,67O1S?]!s7't!s/&:0!s8'ug03?:Q1!-fs'?^O1S?_!sr'F!s/4I!t+-`!u_/6a!s40bO1S?`!s7-cO1S?a!s7-dO1S?b!s7-eO1S?c!s7-f!sx0g!s40h!s40i!s40j!s40k!s40l!s40m!s40n!s40o!'pO$!yA$3!s$AS?dO3S?e!sLCfQ2Wg03?XS?gg03@dS?h!%^4%4CQ?c!&B_$?gQ!s=%;U!s=$b!s=3Q!s=$a!s=29j!s=$`!sT3J!s=$]!s=3FQ!'kh$4CO1!sB2!'l+$?W!&D#$?g!#4B4iQ?K!vI$zQ!%iJ'!%i9'!%i$'!%ho'!%h^';!w#%!%hg,2|Q:C!&EO%!s=/!%3o%!sB734!s=84<!s=9=!s=9>!s=9?!s=9B!s=9C!s=867!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=%!%pj0!s$cS?jQ2WQ;;Q72!s/'0!s/'B!s/&;!s/+G!s/'K!s/'N!s/'R!s/'V!s/'YQ2YQ;;!~A5k!s/'lQ!#A4';;O2S?mQ!%k{$!tL%72!u}%!s=00!s=&YQ?m!t%%S?nQ?!#>k$_!s%&:4Q1iO2S?oQ4GO2S?pQ:4O2S?qQ2aQ!s4$!s/$oQ4GQ2a!sV%!'wA$O4Q4=O4S?rQ7F!tN&!s\C3\O4!#Y?$!&R_&!sYA6tQ5[!sY'7=!sYKY!sY+:!sYJ2@!sY+6!vS&q!wV,S?sO3O9S?tQ9tQ4IQ2_g03B0S?uQ4\!&Y|$2S?v!t&$!s9+Q!sU$O4S?wO2Q1@Q?vg03C?S?xQ1UQ?JQ?LQ4kQ?NQ?Tg03DFS?yQ1|!#A9%3U!tj$PO2S?zQ?GO5S?{Q!&[;&8Q?wO3dQ4lg03EXS?|Q16!'#m$6f1O1Q1!&W{$6f2O1f1f0!&e='4tf3!+ww$t!-i&$O3S?}!#L#$!sI,!$@@$!s/$0O2!sc&6f3O1!sA$!+1f%S?~Q?}!sB&4O1!t$$!sB&g03F6!+u@%3f0n20!#Iv&12!s-%0i2U2b!#LF$Ui2V2b!'MV$V!s+$OS@0Q!uM4?~pB112U!s+$V!s+$OS@1f0Q1<Q1}Q1HQ1|O1S@2!&nW&|!wC%!uM$!sK%!uO$Q1<Q@2O2O3dO4i2W1!',\$WS@3f4f3!u/&L!+6N,Tg03FZS@4!%|>%i!%|>-@5g03GeS@6Q?tO1S@7!w9%TQ2T!#NI%!-n{$3HoS@8g03J=Q:6g03KKO2S@9Q@7O2O2Q2[O3S@:Q!&^|&!wP%S@!+c7&kf!+6-4!ti$LTS@<!#MH+@5Q?tO4!+8I4i!+8I1!sA&!+Wo$7iQ!u@$M^S@=!u@&>O2O1g03NfS@?Q@!+l5%g03P3S@@!sK&AO3!su$!#PS$!#Qc%2O!,V+-TQ!vY+j!vY0BQ!vL0!us+!uj+!,q561TQ!ue0B!ue:j!ueCBQ!uX%Q@?Q@!+`a%Q!uF:!+<LI!,?=1S@C!+?29!,?@G1!+<I+!+//$@DO3S@!sH%!+<MBn!yT%FO!,?Y]!x'2l!x'0G!x'=@FO3S@H!w}@G!w}/@C!we5G!we/G!we;!to0m!to0IQ@7f1!to5!vA+o!ytFI!yt:m!yt:1!u5'I!u5/I!u59!ylI4!,CC1S@J!yl94!,CFG!yVI4!#4+%K!yV_!w_+o!w_0LQ@7f3!w_51Af6!tD%MQ!tG4!w_2!s~$40!s~0N!yi0J!wZ+4!wZ'N!wZ/N!wZ;!tc47!tc%O!v8&3!yME!tl%1!tl0P!y`941!y`:5!u+'P!u+/P!u+7!y^J!,G#1S@Q!y^:4!y^n!,G&`f0!wS39!wS%R!t,&5!s5%S!wVG4!wV0T!yD0Q!w>+8!w>'T!w>/T!w>9!t575!t50U!xe:5!xe:9!tM'U!tM/U!tM5!xcJ!,Ip1S@V!xc:8!xcn:!xcc!vt57!vt0W!x'0V!v\+<Q!&xp,48!sZ0X!vo/X!vo7!vZ39!vZ3Y!t7+=Q1H!#b]$@Zg03Q<S@[Q!s%4!sc&<Eg03RDS@\Q4C!#Ed&!vG$9Q2R!u}&3Q<wQ!sH8<!sH+=I!sH8!,$X$5A!/5o$@]!sV,j!sV?!/96%@^!sV+><!sV?I!sV&_!sV,]!sV?!/;1%@`!sV,}!sV?Q!sV&a!sV+!w_%S@b!#u?+!x`%!wO2!x`+9!x`0cQ?V!x`+!/5V%Q?i!x`>!,|c1S@d!t7+>Q@ZQ!xS@!uR6:!xND:!xND:Q!x@C:Q!x2C:Q!w|C:Q!wnC:Q!w`4!~?%ef0O1Q@bQ@0Q!#NP&21Q@!$8F&20!#NH121!#NH+ZO!#NH$!#NC&e!#89&B!sP$0!,0_&<!sm$dO3Q@ZO3S@fQ!+}0$@!#~7$!x73!,UV1S@g!x7+@f0!x6T<!x6D<!x6D<!x6D<!x6D<!x6D<!x6D<!x6-S@h!x9+012>f1Q21f0O6!vp5;!vp3i!vp+?!x]$!vqR;!vqD;!vqD;!vqD;!vqD;!vqD;!vqD;!vq0j!vq'+046Q1Sg03SAS@k!+qt]!s['2dsQ<A!tP6=!vl&S@lO2S@mf!$9\x!$2Y@|Q7qQ!&-{'!$&M@Q1iQ3[Q5~Q<jO2!$%o$!,%41!$%oXS@nQ3[!,J0+QO2S@oQ<AO2eS@pQ5eQ4G!v]$G!$'j%<A!+8F'S@q!&w+%!#\y&r!vf~!vf:!&$b$!+CQI!vf&<kf0!vep!s{$\!v'&eS@sQ3UQ1tQ@mO2g03TWS@tQ4CQ@lO2O6OC!/USN!~x1mO3S@uQ@u!+l0$<Q!|8`!#3|A>!#3|,S@v!|`&t!sP9<!|`%wO2S@x!|`~!|`C{!|`R=?!|`ryQ3[Q@oQ<t!xz$z!|S7t!|S-{!|S2|!vY~!vY:=5!|SU=@!|Sv=9!|S,}!|S'xO2Q!|N&w!|NXQ@vQ<wQ@xO3S@~Q@~!|Kk!|NB?!#9^&A0O2SA1O3SA2!#=U8?!#=U,SA3!|y%=F!sP8!#=]$SA4O2SA5!|y~!|yB!%^`'!|yL`!|yqA6!|y&=FO2eSA7!|y6=F!|y,A8!|y1A9!|y~!|y;V!|yVa!|ywZ!|y+A:!|y&A5!|y+A4!|yYA3Q=IQA5O3SA;QA;!|yn!||B@!#:L-A<!|v9@!#:G&A=O2SA>O3SA?!#GV8@!#GV,SA@!}I&g!sP9^!s{%AO2SAB!}I~!}ICn!}IR>2!}IrC!}I'g!yp$D!}I7g!}I-E!}I2F!}I~!}I;w!}IU>3!}Iw{!}I,G!}I'B!}I,A!}IZ@Q=jQABO3SAHQAH!}Iq!}LBA!#QpCA!#;A/I!}C9A!#;<'JO2SAKO3SAL!#Q|8A!#Q|,SAM!}n%>9!sP9_!s{%NO2SAO!}n~!}nB!%>Y'!}nLS!}nrP!}n&>9!z=$Q!}n6>9!}n-R!}n2S!vY~!vY:!%7w$!}nRT!}nv>M!}n,T!}n'O!}n,N!}nZMQ><QAOO3SAUQAU!}nt!}qBB!}qDB!#\cCB!#<3/V!}h9B!#<-'WO2SAXO3SAY!#\o8B!#\o,SAZ!~;&Z!sP9`!s{%[O2SA\!~;~!~;Ca!~;St!~;r]!~;'Z!zb$^!~;7Z!~;-_!~;2`!~;~!~;;j!~;Vu!~;wn!~;,a!~;'\!~;,[!~;ZZQ>]QA\O3SAbQAb!~;w!~>BC!~>DC!~>DC!#g{CC!#<}/c!~59C!#<x'dO2SAeO3SAf!#h/8C!#h/,SA!,ub$Q9!uV9!#h7$SAhO2SAi!~`~!~`B;f!~`R?>!~`rj!~`&9E!{/$k!~`69E!~`-l!~`2m!vY~!vY:!$ue$!~`Q??!~`v?8!~`,n!~`'i!~`,h!~`ZgQ>}QAiO3SAoQAo!~`&g03UmSAp!$--F!-r]1SAq!$--9F!$--mHf!y8$r!$-1YfHQAp!uJ>E!$1b9IQ!0A:+As!u[7!/U,/!$4r'IQ2<O2SAt!0>o-Au!sJ3>O2SAvQ2BO3SAw!sD3!0>4'Ax!sA3!0=~5Ay!sK3HO2SAzQ@D!u-%!sA/MO2SA{Q2PO3SA|!sD3!0<f,A}!wY31AfK!wS%~!wb&!/W4V!#9'4!#9-AD!te$SB0O2SB1O2SB2O3SB!#9:9D!#Yh&B4O2SB5O3SB6!#9C8D!#OK&B7O2SB8O3SB9!#9L8D!#Da&B:O2SB;O3SB<!#9R8D!#9R&B=O2SB>O3SB?!#9R8D!#Db&B@O2SBAO3SBB!#zd8D!#9S&BCO2SBDO3SBEQ9v!{75D!{7:HQ21QBE!$0,'!0IIOQBEQBE!#39%SBF!{n%QBE!t@$O2SB!,bE$5QBE!-=b&SBH!yu0H!|$%BI!|$/BJ!sJ3>O2SBK!|$%BL!sD3!t:$M!|'%BN!sD3FO2SBO!|-3BP!sN3HO2SBQ!|-$SBR!sD3MO2SBS!|1%BT!sD3!zJ$U!|4'BV!|46J!|4$BW!x&&F!|45SBXQ2^Q!0C?&QBEO3SBYO2SBZO2SB[O2SB\O2SB]O2SB^O2SB_O2SB`O2SBaO2SBbO2SBcO2f8Q9vQBFQBcf0!s1$GQBbQ9v!,d1$QBE!'%-%B1O5Q1T!s=-t!s=$4O5SBd!s@0!&ES$B7O5SBe!s@1g!s@$:O5SBf!s@0!%hm$B=O5SBg!s@1Z!s@$@O5SBh!s=,!%5C$BCO5SBiO2SBjO2SBkO2SBlO2SB!#zk$VGSBn!sX$B!u>+Q9EQBDQ!s>&?!s>,>ZQBA!s>'<!s>-9QB>!s>'9!s>,=gQB;!s>'6!s>-FQB8!s>'3!s>,<tQB5g03W[SBo!#4b&A!sF,!$#u~!$#u8IQ5x!$']N1@!s]$jQ<j!zP$!#CykBp!utZ<SQ<T!'RC0MO3SBq!t]a!$+JZ<VQ<W!'O~0!t]$!%9y`3[Q<!-5/$SBteSBuO8QBrQBu!ttZ=3Q=4Q!vBcv!#He2@{!%<t%012OSBw!tl[6Q=7Q!vQe=!%c5$SBxeSBy!#G1%B5O2SBz!#G4%!#=|${O6SB|!uD0!+m$$<\Q<tO2SB}!uU&<A!#?p'OSB~!}hx!+r<V!$2v$!$+|,!$%vD<!%kr,!~VD!v,&kQ=?!&%j%@Q<jO!#qEpQ53Q!w0%=9!w0&eSC0QBzQB{O6O=!{ZaTQ=U!{ZcC1!{Z3A8!{Z/C!,/>Z=WQ=X!{Zg!%QC$SC3eSC4!{Z'8O2SC5!{Z'7O2SC6O6SC7!{Z9=FO2SC8!uU&!{Z0C9!{Z~!{ZW!$'],!$$WD!{ZZ`!{Z&a!{Zy!w0%=Z!{Z,:QC5QC6!{ZeuQ=v!{Zd;!{Z4E!{Z0!%IbZ=xQ=y!{Zg!#9m$SC=eSC>!{Z';O2SC?!{Z':O2SC@O6SCA!{Z:gO2SCB!uU&!{Z1C!{Z~!{ZX!%KyH!#~h$!{ZY>2!%`5%3!{ZzB!x$&!{Z+DQC?QC@!{Zd>GQ>H!{ZdE!{Z4R!{Z0!$+#Z>JQ>K!{Zf>!'2s$SCGeSCH!{Z'>O2SCI!{Z'=O2SCJO6SCK!{Z9>9O2SCL!uU&!{Z1M!{Z~!{ZW!$#Z,!#|TD!{ZZS!{Z&T!{ZzL!x$&!{Z+NQCIQCJ!{ZehQ>i!{ZdO!{Z4_!{Z0!+nzZ>kQ>l!{Zgn!{Z&QeSCR!{Z'AO2SCS!{Z'@O2SCTO6SCU!{Z:ZO2SCV!uU&!{Z1W!{Z~!{ZXa!{ZIj!{Z^!'D,%>u!{ZzV!x$&!{Z+XQCSQCT!{Zd;hQ;k!{ZdY!{Z4l!{Z0Z!tlZ?5Q?6!{Zf?!#J}$SC[eSC\!{Z'DO2SC]!{Z'CO2SC^O6SC_!{Z99EO2SC`!uU&!{Z1a!{Z~!{ZW!#ys,!#vmD!{ZY?>!{Z%??!{Zz`!x$&!{Z+bQC]QC^!{Z$9vQBdQBmQ!#bv+!#W1%!#bv3!s>'!#bv2!s>+!#bv1!s>'!#bv2!s>+!#bv$oQB3!'=8&!s>$!xpw!xYA{Q5x!$]SN!#bV$=?Q=?!#bVpCcQBvQByO8!s-%QC1Q!#Ru7=9!#Ru%dQ!#Ru%t!|U/e!|U~!|UQ!#Z|$!#RuP{!|UT=@!#Ru-=?!|Uw!w0$=Z!w0&eSCf!#Ru-!wt%;Q!#O77=9!#O7%gQ!#O7%!wt0h!wt~!wtX!#O7O!wtX!#O7,!wty!w0$={!wt,i!#O7-!wt%EQ!#KQ7=9!#KQ%jQ!#KQ%!wt0k!wt~!wtW!#KQP!wtY!#KQ+!wty!&0J$M!wt,l!#KQ-!wt%OQ!#Gk7=9!#Gk%mQ!#Gk%!wt0n!wt~!wtX!#GkO!wtY!#Gk+!wty!w0$>n!wt,o!#Gk-!wt%YQ!#D,7=9!#D,%pQ!#D,%!wt0q!wt~!wtW!#D,P!wtX!#D,,!wty!w0$?8!wt,r!#D,1eQBl!#D,+!$%d&!#D,2!s>+!#D,1!s>,!#D,0!s>+!#D,%oQB6!'?F&!s>$!#Cm~!#Cm7=MQ5x!$pGN!#Cm%`Q=`!#CmqsQC1QC4O8!s-%!#>w<Z!#>w%t!|=$EQ=F!|=/u!|=~!|=RV!#>wS!wO+!|=Na!#>w/`!|=w!w0$={!w0&eSCv!#>w,!wt&!#>w:Z!#>w%w!wt$R!wt2x!wt~!wtW!#>wO!wtZ!#>w,!wtx!w0$>M!wt,y!#>w,!wt&!#>w:Z!#>w%z!wt$_!wt2{!wt~!wtX!#>wN!wtZ!#>w,!wtx!w0$>n!wt,|!#>w,!wt&!#>w:Z!#>w%}!wt$l!wt2~!wt~!wtW!#>wO!wtY!#>w-!wtx!w0$?8!wt+D0!#>w1fQBk!#>w,!$AC%!#>w3!s>'!#>w2!s>+!#>w$oQB9!'<F&!s>$!#>_~!#>_8nQ5x!$}]N!#>_$>2Q>2!#>_pD1QC;QC>O8!s-%!#9i<{!#9i$D2!#9i&g!{}-D3!{}~!{}Rw!#9iTn!{}T>3!#9i->2!{}v!w0%>M!w0&eSD4!#9i-!wt%!#9i:{!#9i$D5!#9i&!wt06!wt~!wtX!#9iO!wtY!#9i+!wty5!#9i&!wt'7!#9i-!wt%!#9i:{!#9i$D8!#9i&!wt09!wt~!wtW!#9iP!wtX!#9i,!wty8!#9i&!wt':!#9i1gQBj!#9i+!$Sl&!#9i2!s>+!#9i%oQB<!'48&!s>$!#9Q~!#9Q7>@Q5x!%,@N!#9Q%SQ>S!#9Qq;QCEQCHO8!s-%!#4[;>M!#4[%<!#4[%>9!{e/=!{e~!{eQ!#8|$!#4[O!wO+!{eNT!#4[/S!{ew!$,-&!w0%eSD>!#4[-!wt%!#4[9>M!#4[%?!#4[%!wt1@!wt~!wtW!#4[O!wtY!#4[-!wtx?!#4[%!wt+A!#4[1hQBi!#4[,!$a/%!#4[&oQB?!&~t&!s>$!#4C~!#4C8aQ5x!%/HN!#4C%tQ>t!#4CqBQCOQCRO8!s-%!{M=n!{M&C!{M'Z!{M/D!{M~!{MRj!{MUa!{MUu!{M0t!{MwC!{M'Z!{M&E!{M-BoQBB!&pR&CQBC!{+~!{+:;fQ5x!%'lN!{+%?>Q?>!{+rF!zv$\!&n9$!s$'QBGe!~m$HQBag03Y=SDGQBB!$rx$!~l&DGQB?!s8&!#@C$DGQB<!s8'9QB>!s8$9!s8&!#js$DGQB6!s8'FQB8!s8$3!s8&<tQB5QD!&>P&!s;&AQB2fh!|i01=Q1TQ!+gL13Tf1O1O2O2O2Q2!,8@-3!||'HQ1=Q!+gh$gf1Q!+\r2!$8,&2O2SD!$I='1O2SDJO6QBr!tS03[Q@q!$:K-DKQBuQDIQDJO6SDLO9!u'6!+K\1!u'/SDM!2'q'!$|CAG!%6K'SDNf1O4!2+?%!uk5Q1=Q=:g03ZRSDO!sq6F!$uj$DPO2SDQO2SDR!tH+f1!vI'=AO2!/Y_%!vK'!$aM%QBvQB|!ub9!+3_0!ub1S!ub/!ue0DNO3SDT!$~_8G!%8s'SDU!upE[Q!uk;!%#M$DVO2SDW!tN1RO3SDXQ<wf1QDOQ!v/9bO2O5!v12!$0,%!$4s$!v19!'t10!v11Y!v12Q!u{%DUO3SDZ!%%<8G!%;Y'SD[!v-E|!v-;!%&&%D\O2SD]!tK$X!tK$WO3SD^Q=I!v'&WQ!v9C>4!v9%!v;3!#nS$!#sA$!v;8!'\e1!v;1_!v;4!v0$D[O3SD`!%'~8G!%>L'SDa!v;D>N!v;<!%+l$DbO2SDc!tK$^!tK$]O3SDdQ=j!v,&]Q!vIRU!vI'!vK3!#Z?$!#_,$!vK9!'EQ0!vK1e!vK4!v@$DaO3SDf!%-x8G!%L['SDg!vKEo!vK<!%/f$DhO2SDi!tK$d!tK$cO3SDjQ><!v/&cQ!vY`v!vY,!v[3!#KI$!#P7$!v[8!'2^1!v[1k!v[4!vP$Dg!&,\:G!%DS'!vUD?9!vU<!%2j$DlO2SDm!tE$j!tE$iO3SDnQ>]!v'&iQ!vcm?@!vc/!ve3!#Ak$!#FY$O9Q9vQBJQB`g03[`SDoQ1=QBI!&=;/D!&=;-Dpg03\>SDqQ?f!#7]&1!%2]'fDQ2<O1SDrQ4!06}$!%2v&2SDsO6QBJQ!06a+1SO!06`1!%3K&!t|$>QDsQAtf0O6SDti2X1!#A2$X!u+$LQB_Q!u#&K!u#&DpQ!tg&>!tg&2BfDQ2>O1SDu!ta&2BO2SDvO6QBL!t[&2B!tU/2B!tO,vQAv!tO%w!tJ-NQB^!u>'!%7r%!%=w$!uB-J!sk'SDxp+04BQBMf@Q2DQ4I!&bE$Q2DQ2Z!z`'yO6!t&$PQB]!t&3F!t&2!%5c/!t4'zp+04AQBOf@Q2F!t4-F!t4-{!t4&RQB\!v\'Q!v\4H!v\&@DfDQ2HO1SD|!v\&@DO2SD}O6QBR!tu&@D!tk/@D!v\,}QAzf0O6!vY-TQB[!tG'S!tG4M!yf+Q?^O1SD~fDQ2MO1SE0!tO&D~O2SE1!04N'BSQD~O3SE2!t]&D~!x;0P!t]+!&@~,D~Q2P!&hH&!/zA'!s%$!/dc/!&A?0D~!&A?'2PO!&A?-QA{!y<$E3!ua-VQBZ!tb&B0!tb-!%9_%!w~&E4p+04?QBUf@Q2R!w~-R!w~,E5!w~&XQBY!%::$fBf1g03]Hf1Q2ZQ2ZQ4lf0O5O2i2Y2Hr!t,$Y!s+$0SE6g03^YSE7!%:?,B!#Im%!s;0?!#Ip%!s;0<!#Is%!s;0!#Iv&!s;06!#Iy%!s;03!#I|%!s;-!#4f&AQB2g03_m!s@+O2SE8QBrQDLg03a?SE9!0BS$Q2b!#J1$QDIO1Q!&9-%A!&8y%E:!#I?55f!#I?'E;!#O{~!#O{8!&8h%}!#O{K!$YB$6!&8iv!v&$eSE<!#L;&O7O9!#I^$Q!w$0tQ3TQBzO1Q!&3N$2A!&3N%E=!w$4{!w$0>!#{s~!#{s95!w$U=@!w$w=9!w$'?!%0''7O9!$XJ%!w$/=FQ3TQC5O1Q!&,U$2A!&,U%E@!w$3A8!w$0A!w$~!w$;V!w$Va!w$xZ!w$'B!$WZ'!w$$;QCA!w$1g!w$$?O1Q!&#4$2A!&#4%EC!w$4E!w$0D!w$~!w$;w!w$U>3!w$x{!w$'E!$>m'!w$$EQCK!w$0>9!w$$IO1Q!%xF$2A!%xF%EF!w$4R!w$0G!#h1~!#h19I!w$VT!w$w>M!w$'H!$'6'!w$$OQCU!w$1Z!w$$SO1Q!%q3$2A!%q3%EI!w$4_!w$0J!w$~!w$;j!w$Vu!w$xn!w$'K!#te'!w$$YQC_!w$09E!w$$]O1Q!%iS$2A!%iS%EL!w$4l!w$0M!w$~!w$:!%iB%!w$P??!w$w?8!w$'N!#kJ'7O9!'U76!s$'i2Z4HDT!'e/$Zi2[3HDT!s3$[!s9%!s2Ai2\3Hm!$xF$\!s+$Wi2]4__rc!s4$]!ul$\i2^4Hinv!s4$^!,La$n211100001012!s/$0!&hj$Wi2_3Hf!#GM$_!sSE`2H!2vZ$`!sRC!s+$!1+$%n20!sL-123000i2a1e!u-$ai2b4Hsok!s4$bi2c3Hfb!s3$ci2d3Hv!s3%di2e5Hpin!uy%ei2f4Hsc!x8%fi2g4Hsc!v{%gi2h2C!/wQ$h!0A]+f0O6i2i1E!tk$if0O1Q6FQ53Q6CQ6!1T}9!0DV-!0DJF2JQ!0COFf0Q6CQ!//4%BQ1!0FJJ!2%,G3!2%,G!0F2I!2%,`!s-$4SEO!0F236Kf9Q6B!0Ek:BO5!-v@&!-tS,9}O3SEPQ!0@w+!-s&&!-s<'!-sN+!-s`'!-sr'!-t+'!-t>'!-tP'!-tb'!-tt'!-u-'!0<V:BO1SEQO4SER!t\'WQ2[Q7HQ7IQ7IO4SES!s@'{Q6|!02<&Q5a!-nv01Q!0nv/ETO3SEU!0>[$EV!tM,!sf-4CQ6uQ5cO1SEWO4SEX!tR06X!0=r&!'Y^$EY!0?x,EZQ!09y+E[O3SE\O3SE]O3SE^O3SE_O3SE`O3SEaO3SEbO3SEcO3SEdO3SEeO3SEfO3SEgO3SEhO3SEiO3SEjO3SE!$pdZ!/O%%!/CD+[O!/O-i9~Q!-ud%!06\'El!-}P49}!06\$SEm!z9&EPQ6zQEjfK!sp&!sm&yO2QEl!-}U29}!06_$SEn!sf,73QEi!v0N7zQ!0-]5=O!/J$U3Q!&#x%~!0,s-9}!-10$Eo!'l=$E!2++$Q3SQE!/p5$SEq!s]&!0,s89}!0,s$SEr!u^-7QEhQ!0,qH?!#5O%!0%:,:Q8=Q8AQ!0%{58EQ8IQ!/zYO!/fWH!t_,\O!/YH~!/YHB7iQ:q!'gm$Es!/tW-!/2O8:q!/tC'pB!/2O69}!/t=$SEt!wf-8QEg!}PZ!/fe&!-VX/!-PXb!/0%-9}!/qp$!}L:78!uD$u!uD-;QEf!/qsI>!z+&!/ne,xQ8yQ!/on88}Q90Q!/m]~!#5-1!z+~!z+8Es!/m]D:q!/m]A9}!/m]$SEv!w[-<QEe!yyb!-WS/X!yyr:!yy><!uD$w!uD->QEd!/mc=!0;f%p,1SQ92Q93Q!/kp296Q98Q!/j7m9=Q!/g--l!y^~!y^I[!y^F=O2SEx!yaA>!wC$y!wC-?QEc!#?-`!wk$\O!/g1l9}!uC&z!y[<?!u>${!u>-AQEbfL!sk1@!#>|:7A!sf$|!sf-CQEa!z#/!%Z}N9HQ!/b-0>!#?+V!/b-8Ez!-6o$!#>|&!#>q$Ez!/b-99}!/b-$SE}!uS-DQE`!uS/!/a/I!/wm%!s@,9LQ9MQ!/_,79PQ9RQ!/]0m9VQ!/Zd3XO!/Zd~!/ZdPEx!/ZdAEs!}BAD!wm$~!wm-EQE_!/Zg+9~Q9~!z{7EO4eSF0!s_,ERQE^!/Zj6BQ6B!/Zj+!#R\$!t&$6B!/Zj~!/ZjKBO2SF1Q5xQF1!#\YA!u/+Q6B!/ZjgBQ!/ZL'B!/ZL3!tg$2Q3n!sN'SF!'NQ%!s<,`O2SF4!/Z6$F2QF3!s+$4Q8K!s/$2!/Z6%F2O2!/Z6C!tS$!#~_$6BO2!/Z3%!/WZG9dQ9fQ9gQ!/VC~!/VCA!x+-!sS?F1Q4gQ!/V0I!w/,!/Uu~!/UuHE!1bj$O!/Uu,SF5!#<t6EQ!#CTAER!/Q%+EPQESQE]g03bS!y2$[g03cA!s1+d6O3!'tZ$3[!#:s&IO2SF6QF6!t'7S!t'1VQE\!~=N!$U%A!+An8!%[/WhQ!/-s'28!-y1'!#3:F56O2Q7qQ<g!y\,!+A~&!tYW!+Jq$65!t,&ETO2O3SF7!$W1M!-am$!so25a!so%8!tu+!+CjBQ!$WI'!1Bf&54O2SF9!1b-056QF!-ty$!sS+3\!u-$SF:Q;i!sL%;pQ5b!#a^$!#b,'!#k[&fU!#<5/!#X3QEl!t;$!#?w2l!uh%!#?w6EV!zT1XQE[!#:L0bQ4CQ5cQ5c!/yc'5cQ!#:L'5c!#:L~!#:LJ5cO2SF;Q5xQF;!#:LH!uI$!#:Lf5cQ8@!#:L$!s1$!0D70!tg$<Q3n!sN'SF=!#:L%!s<+GO2SF>!#:L%<QF=!s+$>Q8K!s/$<!#:L&<!#:LD!uL$!#:L%5cO!09V0!#D-k!#:L};!#:LH;Q4g!+]2-!#:L?!w/'!+L\$!#:L~!#:LC!#]}%!#eY&!}O%!#PLAEW!#:VBX!}{1!#iP'!}Gz!/h]V66!0zT1!}UB!-Ks&3\!/hWx9}QEY!#XY<EZO4eQ!/gd$EPO2SF?!/ggDO6!/d]/9}!#nL&vQEkO3O4SF@eQF@Q!/g_4:qO3SF!#q6&EZ!s/'!#o7&!#og'!#p['ERQ!/f++O3SFB!/f-3:qQFBO4SFCeQFCQ!/f%1f!&Y#$FD!/f%7f!&Y#$FE!&Y#2FF!sQ6>O2SFG!/f%$FH!-~7$FI!/f%$dQ9vQFFQFIp+03c!s4$HQ4Tf9!/f%5FD!$I@%;7Q6tO!/eE1!t\$!sD&!/ec4FG!sD-1O!/eQ1FJeQFJeQ:3Q;7!u,%:6O3SFKeSFLQF!/V\$;Q!/^q-!-iIZQ:TQ:WQ!-g,c!/XGiQ:ZQ:^!+~m~!+~m;Q:aQ:dQ!-|$c!/QD~01RO!/=g~!/=g;fQ!/N55!tZb!/N5rQ!-zb~!-zb:Q:iQ:kQ!-xAc!/Kfi!/D4'!#rZ/\O!/D4~!/D4B!/GV/\O!/GV~!/GVc[O!/GV~!/GVO[O!/GV|Q:pQ;:!/G>$FMO2Q3nQFM!/Es9;:!/G>$FN!sO&N!sO>rO2SF!2%'%FO!/G>9;:!/G>$FP!sO&P!sx=75O2SFQ!sO&QQ!/G>8;:!/G>$FR!sO&RQ!/G>8FSeQFSeQ:yQ;:Q;3O2SFTeSFUQFTQ;5Q!/Dv'h!$g$,!/Ds$FVeSFWQFVQ9v!/>e/@5Q;<O4SF!/?#3@5Q;>O4SFY!s@7@O4SFZ!s@6!/?['EU!/DQ$F!s'$\!sk7CO4SF]!s@7HO4SF^!s@7LO4SF_!s@7OO4SF`!s@7SO4SFa!s@7WO4SFb!s@7ZO4SFc!#BB%dO2SFeO2SFfO2SFgO2SFhO2SFiO2SFjO2SFkO2SFl!/AX$;dQ!/ABZ!&=%$!&kR02O3SFm!|__SF!%z0Z;oQ!/<R2!t]$o!t]_O!/2E3@5!$2H$Fp!$2H$F!}k$r!#Yg%Fp!/<R,FsO!/&T$@5!/<M/;!,3a0@5Q!/<+&!s1%!+u>3FXeSFtQ9vQFYQFl!x#$|Q!/;cZQ;~Q!/9W6!/]l~!/]l;Q<2Q!/7H6!/[8d!w~56tO2SFu!/7E0Fu!/7E3@5!/7E/!/771@5Q!/7%&!s1%!wu5YeSFv!wu$ZQFk!#ws,!/6ev!/w2~!/w2;Q<;Q!/4V1!/shd!/4S?@5!$#O$Fw!/4S0Fw!/4S3@5!/4S/!/4E1@5Q!/47&!s1%!x-5ZeSFx!x-$\QFjQ!/F-+bO2SFyQ3[QF:!~B&z!v_Z!#ck_!#^Z%8!#c`BFy!#Xpa!uR~!uR;!#l=$!#`Y'!uR=z!uRa!#3%8!$FJ'F{!#jC%!y~'{!#ji$!y~1EUO!/;S4F[O3!z13!,-V'F[O3SF|!z?+F|!z?6\e!z<$]QFiQ9vQ<BQ!/:H[<KQ!/79/2O2SF}!vW_Q!/79'<QQ!/4`i!''_$Q!#>z`!tI[VQ<WQ!#>f`!,>5%!%Cs$L!%Cs5!,LU8Fp!-vr$F~O2QFs!#H@$!-yg:F~O1Q!-yR=@5!-yR/!-yD1@5Q!-y6&!s1%!z45]!z4%^QFh!xR$uQ!-x'[<}Q=1Q!y~fvQ<xQ!-r5l!'/2%!y~~!y~=!'-g$!y~h!-mh$L!%GP%!y~H;FO2SG0!#4~$F!-^z&Q!-f1=G0O1Q!-ey=@5!-ey/!-ek1@5Q!-e]&!s1%!z-5^!z-%_QFgQ9vQ=GQ!-dR[=OQ=R!z-f!-a0$!-^\l!',^%!z-~!z->WQ=X!z-j[!z-+b!z-KJO2SG!3Wp%G0!z--!-RX:G1O1Q!-RH=@5!-RH/=!sD4!-R+&!s1%!z-5_!z-%`QFf!xZ$hQ!-Py[=pQ=s!z-giQ=kQ!-K'l!'+2%!z-~!z->xQ=y!z-j|!z-'!-?#HFp!-</$G!#C6%G1!z-/!-?#9G2O1Q!->o=@5!->o/!->a1@5Q!->S&!s1%!z-5`!z-%aQF!s/$>:Q!-=H[>BQ>E!z-f!-9~$!-7Rl!'&^%!z-~!z-=!'&;$!z-h!-3,$L!%S%%!#56HQO2SG3!z-&2!z--!-'N:G3O1Q!-'>=@5!-'>/!-'01@5Q!-&z&!s1%!z-5a!z-%bQFd!xZ$[Q!-%o[>cQ>f!z-g\Q>^Q!,{yl!'%2%!z-~!z->kQ>l!z-jo!z-+v!z-KUO2SG4!z-&3!z-/!,ou9G4O1Q!,oe=@5!,oe/>!#bt3!,oI&!s1%!z-5b!z-%c!#s,%>{Q!,nQ[?1Q?2!z-g|Q>~Q!,i_7!#h#[!&}s$!xfh!,fl$L!%XY%!xf<!#gu$G4!xS/!,_59FqO1Q!,^}=@5!,^}/!,^o1@5Q!,^a&!s1%!xS5c!,^a4SG5!#uE'!,^a-@5Q!,]]%!,^V<F[Q!,]b&O3SG6O4SG7eQG7Q!,]_+!,@#%!,]1g!s/0!,]$&!s$3SG8Q!,[o,!,\p0!,\e0!,\Z0!,\O6EQO2!s<6WO2Q!,\X-O3SG9!,BG%G6p!,:1$!,\Z;Q?UQ!,\M9!,\@4!,\8'!,\0'!,\$'!,[x'!,[p4!,[h=!,[Q'EQ!s/'!t$'EWQ?d!vp5!s$1SG:Q!,V+$!,L2FEUQ!,K>&!0{C$!,Js-!%'G$4Q?nO3!,Ji%!,H%A!%'d'O!,H-%EW!,Ha4?rQEQO4Q?!$;H$9SG;QFBQ4IQ!,Gz3!s@$O4SG<!%Yz$?vQ!,Gu1G8QG9Q!,Gp-?zQG6O5!%+O'8QG<!,Gb$Q!,Cs<!,4d+k!%cn-G=Q@6QG;O1SG>!,Ci7Q@8Q@9QG>O2!,CU&G?!$:r%!,@`'m!%3H$SG@!,-n>G=QG;!,,L53k!'}41GA!'rZ'!,<#&G=Q@=!tw&B!+|+&G=!#33&@!sA&CO!,C>H@GQ!uf0G?Q!,=pC!u2-!,=p8!tg,!,=p'!t_:!%8YIn!v63D!2X$$G!%82$!%8_/nO2SG!'u4$!,B]LBO1SGGO3SG!%;>$!+$`B0f1O2SGIO!%8{8SG!%;^H!zP2n!zP0K!w`4!z'+GIO3SGL!yz@K!wn/GD!y_5K!wn-GK!wn;!to&@LQG>!,BM,!t\+!v1+1!{a'M!yU@L!{a:o!xQ3N!u$+!,BS'L!yp/L!u$9!yhI4!4/u1SGO!yh&PQ!yh34!x?$!y$%!yh@!yRJ4!yR%R!yR<S!yRH@4Q@PQG>!,BI,!y9,MQGRO3SGT!wR?!%rM$2!z30U!yL0O!wJ+!,BC&GU!yL/U!wJ;!t]2OQ@SO3SGV!t]E3!t]0W!yD943!x,3X!tx+!,B7&GW!tx/W!tx7!yBJ!43Y1SGY!yB&Z!yB56O2SG[!yBl!43b>SG\!y?H!wP0!,B7&7!}d']!wYE6!wY0^!y80!,7P+!,B7&G^!w>/^!w>9!~s2!xU;7!w@3_!t=+!,B#'!xU/@!xU6!xS?@d!x8&`!x85:O2SGa!x8l!46<>SGb!x8H!vR0c!#<v/!,:g+!,AZ0:!x&0c!wa/c!vJ7!st%!,2Z+=Q@ZQ!,/Y'SGd!,=A2!sQ/!tG/;!tG0e!,=A,Ge!tG&!,=A4!,7m,!,<~$!,4m+1!,:$&SGfQGdQ@eQ!,8sB>!+5]9!,8p6~!&6X8>!+K3C>!,40C>!,40C>!,40C>!,=36!,7x/SGg!ux5=!ux:!,7x:u!&<^8=!+NSC=!vFD=!vFD=!vFD=!vFD=!vF5SGhp!,M?$SQ!,7KnA1f0Q!,3w-@rQ!,0U'A1!+H{+0!+H{$SGi!+<]OA2QA2!+<]&Gj!+TUaA<!u/&tQA>f0Q!,+S-@|Q!,%1'A>!u/,=!u/'k!u/Q?QA?!u/+l!u/cI!u/%=FQAKf0Q!+|a-A9Q!+y?+K!u/,J!u/'m!u/QLQAL!u/+n!u/cV!u/&gQAXf0Q!+tG-AFQ!+p}+X!u/,W!u/'o!u/QYQAY!u/+p!u/cc!u/%>9QAef0Q!+k`-ASQ!+h>+e!u/,d!u/'q!u/QfQAf!u/+r!u/bB!z4%!&-O$f0Q!+bT-A`QAa!%m7'CSGs!+FzPBQBB!tw+t!+^r~!+^r2E!+^rCE!#7ECE!#7ECE!#7ECE!#7ECE!+^f-G!,>-$!+^f8E!+L9&GvO2SGwf0Q!+[g-AmQ!+XE'Gw!y|+Gv!y|'x!+XHRGuQ>}QGwO3SGyQGy!x9+zQ!+XFHH!%h[5SG{!#De4HO2SG|!#DekJ!#De?}!w5&!s$-!#De0!+XIBG!uM2AsO3SG~!uM5GO2SH0!uM,!+Wu$!+W]$!+WH$!+W%-AzQGG!#QM$!+V_$!+VH4!+V?'I!uX?H1!uX;!|J&DnQ>]QDmO3SH2!#>R8F!z''H3O2SH4O3SH5Q!+S>'Aq!#AM'HQ21QH5!#>w&H6!uH$!z$NH5QH5!yr'H!5JB$4QH5!tU$O2SH8!s9$5QH5!+S%'H9Q1TQ!+Rc$!+RK$!+R3$!+Qi-BQ!vn$SH!wB$!+QG$!+Q,4BWQ!+^b2SH;!+Ps/H!uN$<O2SH=O2SH>O2SH?O2SH@O2SHAO2SHBO2SHCO2SHDO2SHEO2SHF!+Ps&H7QHF!+Ps$H8QHEQ!+Ps'H5!$EA%DQ!+Ps-H5!$>X%DVO5SHG!s@0!$7j$D\O5SHH!s@1g!s@$bO5SHI!s@0!$&6$DhO5SHJ!s@1Z!s@$lO5SHK!s=,!#tW$H3O5SHLO2SHMO2SHNO2SHOO2SHPO2!&oV%H2!u9+Q9EQH4!s>&Dn!s>,>ZQD!'mN&Dj!s>-9QD!&pF&Dd!s>,=gQDc!s>'^!s>-FQD]!s>'X!s>,<tQDWQ!+Pi4DQQ!+MvnOO3SHQ!#v{^SHR!t][!+Mv4!t]$S!t]_QBteSHTO8QHRQHT!$6+Z3Q=4Q!v7c!'$#,!+MWa!v2cxeSHV!#<8%DWO2SHW!#<;%DVO2SHXO6SH!'|n,B~QC0QHWQHXO6O=!vjaTQ=U!vjdZ!tk,!+Hga!vjbC3eSH[!vj']O2SH\!vj'\O2SH]O6SH!#EI,C9QC:QH\QH]!vjeuQ=v!vjd!&z:,!+Cwa!vjc=eSH`!vj'cO2SHa!vj'bO2SHbO6SHc!t}-CQCDQHaQHb!vjd!$;c$!vjcd!tk-!+?/`!vjcGeSHe!vj'iO2SHf!vj'hO2SHgO6SH!&v:,CMQCNQHfQHg!vjehQ>i!vjdi!tk-!+:?`!vjcQeSHj!vj'mO2SHk!vj'lO2SHlO6SHm!t}-WQCXQHkQHl!vjd!+5c$!vjcn!tk-!+5O`!vjc[eSHo!vj&H4O2SHp!vj&!#HW$qO6SH!&|=,CaQCbQHpQHq!'3S&HGQHP!#B{,!#:X%!#B{3!s>'!#B{2!s>+!#B{1!s>'!#B{2!s>+!#B{$oQDX!+0s+DVQCcQHUQHVO8!s-%QHZQ!#8A/eQCf!#8A-!sK%_Q!#4z/hQCi!#4z-!sK%dQ!}[0kQCl!}[/!sK%iQ!z<0nQCo!z</!sK%nQ!vu0qQCr!vu2HQHO!vu,!#HT&!vu3!s>+!vu2!s>,!vu1!s>+!vu&oQD^!'oc+D\QCs!vO$[O8!s-%!v84uQCv!v8/!sK%!v82xQCy!v8/!sK%!v82{QC|!v8/!sK%!v82~QD0!v82IQHN!v8-!#KL%!v84!s>'!v83!s>+!v8%o!v5$g!s>,D1!uj$`O8!s-%!uS3D3QD4!uS/!sK%!uS1D6QD7!uS/!sK%!uS1D9QD:!uS2JQHM!uS,!#M_&!uS3!s>+!uS&oQDj!'Jf+DhQD;!u,$eO8!s-%!tn4=QD>!tn/!sK%!tn2@QDA!tn2KQHL!tn-!#O5%!tn'o!tk$Z!s>,DB!tH$jO8!s-%!t14DQDE!t1-BoQH2!'7]+H3QDF!sZ$o!'4j1H8eSHs!ta$9QHDQDGQH2!'4h+H4QDGQDn!'4h+Dm!s8$j!'4h+Di!s8$d!'4h+Dc!s8$^!'4h+D]!s8$X!'4h+DW!'4h5DRfj!uK-!'4-,i!'4-<DRO2SHt!#:[&QO2SHuO6QHR!sq-KQHTQHtQHuO6SHv!&{l4!'3SLI!'3S+Hw!'3SE!&{H8H!sl-x!t=+!&zI$i!'3H8!#Kr%QHUQHY!u86!'3%<HwO3SHy!#e&8I!'3%+Hz!'3%[H!sl-{!tK1xO3SH|!&}0'!ue9!'2~6!#9T%!#9q$!ug6!'2_3!uY%HzO3SH}!#gF8I!'2_+H~!'2_[H!sl,I0!tH$|!tH${O3SI1!'#y'H{Q!uoC!'2\9!#8h%!#9,$!uq6!'2=3!uf%H~O3SI2!#io8I!'2=+I3!'2=[H!sl-4Q@[Q!uf$QI0O3SI5!'&z'I0Q!v#R!'2::!#8q%!#96$!v%6!'1s3!uv%I3O3SI6!#lP8I!'1s+I7!'1s[H!sl-8!tH$5!tH$4O3SI9!'-3'I4Q!v7`!'1p<!#9o%!#:4$!v96!'1Q3!v-%I7!#o>:I!'1QdH!si+!t?$9!t?$8!t?$!uw&8Q!v;m!'1H?!#;V%!#;s$O9SI:Q!'1K$HCQ!'1F7F!$1@-I;QDqQG:!'1A4QDrQ!'1%&D!4ej$!'0G&HB!'0G2!sm,!'0G+QDuQ!'05&!'/d1H!3zj$!'-`&F!'/d$!'/N$DQBMQDyO6SI<!sU$PQH@!sU3FO2Q!'-o$CQBOQD{O6SI!#?[$:QH?!'-X2!tm,!'-X&GGQ!'-Q'GGO2SI>O6QH:!t7&G!'8c$@!'+r$GG!$0m&QI>!'-Q6H>!'-Q2!t@,!'-Q&D~QE0QE1O6QE2Q!'+W1H!&B1$=QDPQ!'+?$AQBUQ!''}&H;QH<QE6!'&5/!#A2$H4!s;0!#B1$Dm!s;1j!#@Q%!s;0d!#@T%!s;0^!#@W%!s;0X!#@Z%!''F7DRQE!#e{$vQ!''14HtO1Q!'&z-E;QE<!#@3&O7O9!#>$$!'#j5HWO1Q!'#[-E>QE?!#cS'!sa$ZQH^!&|K5H\O1Q!&|<-EAQEB!#O/'!sa$_QHc!&y+5HaO1Q!&xu-EDQEE!#L3'!sa$dQHh!&ue5HfO1Q!&uV-EGQEH!#It'!sa$iQHm!&rF5HkO1Q!&r7-EJQEK!#HB'!sa$nQHr!&o#5HpO1Q!&np-EMQEN!#GM'!&k`%SI?!$b=0!s$,!zG$!&kHA!s24!&kM%!s+$!&kE%!s+$^!&j<G_!sLH!&k0c!tl$a!s+$!&jt%!s+$d!s+$!&kI$!4t<$g!s+$!&jN1!t+$!&jI%EQ!&=H%DQ!&fN;D!&fN:D!&fN'!&f=~!&f=J7MO4SI@!tT'WQ4k!&f5%!3{X52Q5H!':m,1O1SIAO4SIB!sf06XQ7M!t$&C!&e7,IDO3SIEO3SIFO3SIGO3SIHO3SIIO3SIJO3SIKO3SILO3SIMO3SINO3SIOO3SIPO3SIQO3SIRQ!&bu1IQQ!&bG1IPQ!&_y1IOQ!&[K1INQ!&Y?1IMQ!&Tt1ILQ!&Rh1IKQ!&N]1IJQ!&LW1IIQ!&L%1IHQ!&If1IGQ!&E11IFQ!&Db-I@QIE!&Db6D!yr$!z@,!&Db+D!&1<~!&1<D9mQ5xQ9m!&11H!u>$!&DWgD!&DW+D!&DW3DO2SISQ3n!sN'SI!5Lw%!s<,`O2SIU!&11$ISQI!sB$IUQ8K!s/$S!&11%ISO2!&DWCDQ6D!&DW&!tJ$V!&DZ~!&DZv!x/-!x\B!&DZL!w2,!&DZ~!&DZ0!&D-8!2n%%!#YK$!&0V6I@!&0V/IBQIDQ!2rs$F6Q!&,K$I!+s<$!sa4B!sa1!#5R'QIV!tZ&!&DR%MO2SIWQIW!&PM5ICO4eQ!&-%D!&,};IRO3O4SIXeQIX!&,}%!&,l'I!#8e&!#7Z'I@!&,Z'SIY!&,V6IYO4SIZeQIZQ!&&D$!%m'$!%la'!%lM$!%l9$FZQFjO2SI[O2Q!%d/'I[Q!%_D+jQFxQ!$zn&!$zl2?GO4SI\eQI\!$z=y4kQ!/X+4SI]Q!$z,k7M!$yo1SI^!/WI/!$ym~!$ymi7M!s/,!/R~CI_!$yb+?lQ!/D`'!$x=17M!$x=&9SI`QIY!$x;7!s@$O4SIa!$x;:I]QI^Q!/@f/Ia!$x&G!$wo$I`O1SIb!$wo>IbO!$wo'IcQ!$wXCI`!$c|+!$w=:!tE%d!$w=6!sA%eO!$w=K!u40Ic!$w=D!to-!$w=8!tg,!$w='!t_:!$db8!$vl-!$v`SDO1SIfO3SIgQ!$utRGK!v+4!$uSC!wu/!$uS7!wm-K!v+;!wT'LQIb!$uS,IcQ!$u<C!tN/!$ty7!wT-L!tN9!wL:!$tP,!$tDFIgQ!$sXOIb!$sX,IcQ!$sJ@GU!u`0!$s77!w0-U!u`;!t<+!$s%?GW!t<0!$rS7!t<-W!t<7!vt:!$r&,!$qvFIgQ!$q5LIcQ!$pv@G^!uN0!$pc7!uN-^!uN9!$pc3!sz/!$pH7!zB-!vJ6!vH:!$p:,!$p-FIgQ!$oEX!#4~-!$oE4Gc!v0/c!u46!$m>-GgQ!$g,,GiQGjQGkQGlQGmQGnQGoQGpQGqQGrQGsQGtQGxQ!$Us:!$UM-!$UAFIgQ!$TXS!$T2-!$S~OIfO3Q!$S==!$RY$!$R9$!$QX$!$QK$!$Q=I!#7i$hQH?O2SIiO2SIjO2SIkO2SIlO2SImO2SInO2SIo!$PC,Io!$PC'InQ!#}3'ImQ!#i6'Il!#i62!#e'$I_!#h{OIk!#h{8I_!#h{IIjQ!#hX'IiQ!#h5$!ui$!#h58I_!#h5+If!#h5+IfO2SIpO6QIh!#fl%If!#h5-If!#h5+p!#h5NI_!#h5C!#a5~!#a5~!#a5~!#a5J!/]%'102!t3$!s'$!tR%!sF=i2j3A0!x/%ji2k3A0!&Gz$ki2l3P2'!s3$!&N[$Wi2m2CM!s2$!#SW$hi2n2C!u9%n!s+%i2o3C5!sw%oi2p3C7!&g[$pi2q3C6!x8%qi2r3U2!s@%ri2s3U2!tF%si2t3U2!sz%ti2u3U1!#T?$ui2v3U1!'O\$vi2w2U!s?%wi2x2U!s>%xi2y2U!sq%yi2z4HIM!&hw$zi2{2UO!s2${i2|4UPB!sN%|i2}4UST!sh%}i2~3US!s3%~i303FRIpB2130i313Pz!wT$31i323Pz!x#$32i333Pi!uy$33i345Pstr!vB$34i352PS!s2$5i363MO!s?%6i371T!s1$7i383MZ!s>%8!s9'93_H9pB0139i3:3HGR!s3$:i3;3_H8!s3$;!yo7!z=/i3<3_H7!sS$<!sSE=3_H!yk$3=!sSE>3_H5!sS$>!sSC!sF+0!ss;?3_H4!ss$?!sSE@3_H3!sS$@!sSEA3_H2!sS$A!sSEB3_H1!sS$B!uwEC3_H!s3$3C!sSED2_H!sR$D!sR?!|v$3E3Hf!}'$3Ei3F3HIN!s`$Fi3G4HOUT!s4$G!uDEH5H!zG%013H!tqEI3HPB!sS$I!sSEJ3HHD!sS$J!sSEK3HPV!sS$K!sSEL2HW!sR$L!sREM2HS!sR$M!sREN3Hsp!sS$N!sS=i3O2RF!wB$Oi3P2Ch!s2$Pi3Q2Cp!s2$Qi3R2Cw!s2$Ri3S3Hol!s}$Si3T3Hao!s3$T!weEU4Eout!sT$U!sTEV3Ein!sS$V!ubEW2Lh!sR$W!sREX2L!v5%X!sREY2Lw!sR$Y!{+EZ2HC!sR$Z!s+$@i3[2MF!s2$[!t8C!sL$A!sLH!}_F\3HR!tY%\!sSC!wNC!sl$C!sLHD!xBE]2Zs!sR$]!sxHP!v/HQ!sLHR!x/C!v{%i3^2MP!s2$^!w/E_2M!}E%_!tRH!#65E`3Hpb!sS$`!syHD!syEa3Har!sS$a!sSEb3Hsc!sS$b!sS'1!{X<c4El!4I{$3ci3d3Eh!s3%d!xxEe3Ew!sS%e!sS=i3f3HS!#;@$fi3g3HR!|j%g!t/Eh2H!#8&$h!u>+0!u>;i3HD!#A'$ii3j2P!#;X$ji3k2P!#<9$ki3l3P1!s?%li3m3P1!t9$3mi3n3Hs!#5,$ni3o4reg!uP%oo").
Qed.

(* [comment removed for export] *)
(*         (E14 gzip wrapper,           ): pro_a at status 57 (GZIP_STATE, wrap 2). deflateStateCheck takes the status
   bitmask path, as at 113 (57 is the mask's bit 0). *)
(* zlib 1.4 (                 ; STATEMENT CHANGE on a code fact): the walk ends at + 0x84 (`li a4,5`, deflate+0x704 in the
   1.4 UBSan ELF, where the status paths join), as pro_a's does; the offset mover had put + 0x88 here. *)
Lemma pro_a57 : forall regs,
  ds_status ds = 57 ->
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_deflate) : word) mem s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0x84)) : word) M s6u_rom)
    /\ DI M M ds /\ FRM M regs /\ rom_clear M AddrU.img_lo AddrU.a___init_ssp_1
    /\ getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 10 = zw strm /\ getr R 11 = zw flush
    /\ getr R 13 = zw (ds_status ds) /\ getr R 12 = zw (2 ^ 64 - 2) /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r [2; 8; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r)
    /\ agree_out [(sp - 64, 64)] mem M.
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6u_1 ()) [] "#3iOp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>g006KS1?g00N^S1@g004kS1Ap,2dsO1g008OS1BQ11!t''1!s%$!t1&CO1S1DO1S1E!s7%FO3Q1?Q1=g006eS1Gf1g007lS1HQ15Q1B!sj$!u<$IO1S1Jg008mS1Kg009IS1L!sL$JO2dO3O2g009lS1Mg00;6S1Np,1p!t6%O!t6'Q1Gf2Q!t+,1!t+&PO1S1QQ1KQ!sz&Q!sz&Q1Mp,5flushO1!sl/3Q!tr0!uX&R!si-R!si$S1S!sl&2sp!si14!si-3O1!sa-!s7%!sf&TO2p,2raO3g00<Bp,3ROMp,3memp,1Sp,1pp,2zp!wK$!t{'!sX$!tB$g00=VS1Ug00>kS1Vp,2HHO<g00@AS1W!suC2spQ1UQ1V!sI'!s+%2dsO<S1Xf0Q1Xg00APS1Yg00Akg00C2S1Z!v8'2!xy-!z;51!s/1!yB,[O1S1\O1!s$'S1]!s,%^O1S1_!s?,!s<%`!t=71Q!sO5a!tf:1Q1^!sR1O1S1bg00DD!v6=O6S1c!v[1g00ESS1dg00F0S1e!|&&!tE$!|r$fO2S1g!vg/;S1hQ!v]$GU!wVXg00HdS1i!}>,JDS1j!s5,KbS1k!s5,M@S1l!s5&O?S1mQ1Y!zV$@g00O<S1n!u++!s0'O3S1o!sM/P\S!th$!sM%p!sM-q!sJ%Q!ur-e!sE-rO2S1sO2S1tO2S1ug00R?S1vQ1>!s%$v!~n%RYS1wQ!#4d%8!wU%xO1S1ypB1000S1zQ1z!vU%S;S1{Q1Zg00TDS1|p,2fxf:!|n$<!x_-1!y0-1!s57D!xi,}!x|3!s=%~Q1KO3S20!w@+UKS21O5Q!tE'1!tE4!tB8!t-922!t-&3f0Q21O5S24O3!w>$!}aMf0f0!}Y'25!vA%V\S26f0f:O2!s7%X4S27f0!{u4!s%5;!tj'8!t{39O1S2:!|`=!s+%]O!u`8;O3S2<!yi'=Q1G!vY&!#5W$8O1S2=!v+&>!#6B%1S!yZ$2?!s]9R!sU&@!sU$g00YBS2A!v8&B!u@$S2BO2S2CO1S2DO3S2E!sq9J!sq&FO2Q1OO3S2G!sO9Q!sO&H!#8{3S2I!uT<\O1!s^&JO2S2KQ1MQ!#<6'!sc%L!sc<2Q1[O1S2MO1S2N!sn&O!tN$Q2Ag00Y_S2PQ1RQ!uc%QQ1RO2O1S2RO3S2S!t#<3!td+!#9k+S2U!sV$6Q15O1S2VQ1?g00Z<S2Wg00Z\S2Xf0g00[iS2YQ2VQ2@Q!s/&>!s/'O!s/'J!s/&!tB,D!tB&!s?41Q1!wl$Z!sG&g00\IS2[Q2VO1O3!s$,S2\O2g00\iS2]O3S2^!#==,f1O2S2_Q1Gf<f1O2O3!#3E$i201rpB1120g00]IS2`Q2Yg00^VS2aQ1@Q1@O2S2bg00_6S2c!s9%Q2CQ2BO4Q2[Q2bO1S2dO3S2e!}L%f0O3S2fO2!s$9i211MpB0121O2i221R!s3$2O2f0Q1hQ1u!w0$mQ1tQ!#5f/!#5@%Q1{Q1Z!#3o'>Q!#44&Q21O5Q!#30&!~Q$Q!~L$!|F$YQ!|u%!|D%!{W%!{4%!z_%!z$%!y,%!x[%2VQ!vc+!vZ%@!vZ/!vU%Q!u_=!uZ'!uU/!uL%YQ1oQ1s!uUGB!uUEB!uUkD!uUd!uL%YQ1qQ1r!uUGF!uUEF!uUkH!uUdqQ1rg00_V!u9$`Q1aQ1bQ!#A22Q!#@f/f=O<!#9b$`a!s]/!#:`3dsO8S2g!sR%b2Q1Z!sI/2dsO4S2!#AX%cBS2!#@v&!s8%d_!sW/p!sW+j!v&$`!ts-3memO3S2k!s_%enS2l!t8,g00g8O3S2m!s_$l!#=w'hFS2n!#Jk$Q1gO3S2o!#@1$iYS2p!w/$y!~^+1g00j2S2qQ1xO1S2rO3O1Q!sM21O1Q!s@%S2s!#4>&31x!wa$3S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2z!y,&gQ2z!z$GK!z$EK!z$kM!z$c!uL&YQ2hQ2y!uUGO!uUEO!uUkQ!uUd!uL%YQ!{',2x!u\GS!u\ES!u\kU!u\d!uS0YQ2jQ2w!u\GW!u\EW!u\kY!u\d!uL%YQ2kQ2v!uUG[!uUE[!uUk]!uUd!uL%YQ2mQ2u!uUG_!uUE_!uUka!uUd!uL%YQ2oQ2!#BNGc!uUEc!uUke!uUdoQ2tfVQ1m!#;3$jTS2{!#;o'g00k]S2|!#:t&!#Ir$g00lkS2}g00mJS2~!s8$miS30Q1@Q!#V]'O2S31g00oAS32!s@43O7S34!uL$!t>/10YS35!t>'RQ2}!s%$~O1O1S36Q!t2&j!sp-7Q!t,&!s;/8O7S39!t,51eS3:!t,,!sx,k!sc-;!sx'!s;/<O7S3=!vD$131!sz+Q!#aw&!#Si%1SQ!#Y&+6S3>!sX%4B!#?d,2zp!sK-4S3?!sK%5Q!sH93S3@!sH%6k!#[?W!sr-<S3Ag018>!s7$!wZ,!v],!um,!s]-5S3BO2S3CO2S3DO2S3EO2S3FO2S3GO2S3H!|%Gh!|%Eh!|%kj!|%c34Q3HQ1YQ39Q3G!uUGl!uUEl!uUkn!uUd!uL%YQ3=Q3F!uUGp!uUEp!uUkr!uUd!uL%YQ3>Q3E!uUGt!uUEt!uUkv!uUd!uL%YQ3?Q3D!uUGx!uUEx!uUkz!uUd!uL%YQ3@Q3C!uUG|!uUE|!uUk~!uUd!uL%YQ3AQ3B!uUFp+01A!uXD!sL$!u[jp+01C!u^dA!#:U$9NS3I!u2%O1Q1Y!#:c-!s7$Q2`g01:c!#:p?!#:,,8!#:|-O3S3J!sk$!#T;%Q!#fK'UO2Q1UO3S3KQ2tO2S3LO2S3MO2S3N!wAME!wAHE!wAnG!wA`!s]%f0Q!w<-3N!w?53M!uzMI!uzHI!uznK!uzh!ui51YQ3JQ3L!urMM!urHM!urnO!xnj!u^$1YQ!{f$!ugMQ!ugHQ!ugnS!ugj!u^&f0!uc$!#y~%Q31Q1dQ1R!#zG,2S3OO3S3P!sL-7!#zg/3Q!sA-;!#z[/3R!sA%g01<3g01=G!#4K,1S3SQ3SO3S3T!sh+g01>fS3Ug01?CS3Vg01?cS3W!sA%@C!sf/O2S3XO1S3Yg01Ad!t%1ZO2S3[Q3[O3S3\!#6^$CGS3]g01CcS3^Q!sI%_Q3]Q3YQ3YO2S3`O2S3aO2S3bO2S3cO2S3dO2S3e!y$JV!y$HV!y$nX!#9tcPQ3eQ1YQ3QQ3d!u^JZ!u^HZ!u^n\!u^d!uU%YQ3RQ3c!u^J^!u^H^!u^n`!u^d!uU%YQ3TQ3b!u^Jb!u^Hb!u^nd!u^d!uU%YQ3\Q3a!u^Jf!u^Hf!u^nh!u^d!uU%YQ3_Q3`!u^Jj!u^Hj!u^nl!u^d_Q3`g01DAS3f!#:+&@!#]/-Q!#_I2!#^3&f0Q33O7i241z!sx$4frQ3OfEO6!sfHQ3O!sg$Q!tG&7!tG3!#_R-36f0Q38O7!t8&o!#;T+fB!t?2!s^1!sO,!sf$!t<';!t<4:!t<3<!t<+l!#<O+f?!t<3!#`A0!$8_+3<O7g01D]!$@=R!#^b&2HHO!y;$1YQ3]Q1U!$Aw$2Q3]!sN%!$/G$!$,?%1Q2Z!#<t$gO1S3hO2S3iO2S3jO2S3k!sn,3^p,1SO2S3l!s5$U!#aO$!$4o@P!$4o73mO2Q!t4%nO2S3!$;d$Yg01F6S3pQ3^!xl+!u,$Q3U!x},3O!sc&O2S3q!tn/!x0+!s[+!xA+!s[0r!s[1:!s[3!w`+!#B=$!#AZ'2!sj-s!sj0!#{k&!t|,!#{|,!s[,t!s[0!$H5'2S3u!s^&!s:'!vv-EO1S3vO1S3wO1S3xO2S3y!v\&zO2S3{!s|/g01FRS3|!y?$!uK/!s8'Q3[O2S3}!tc+~!sb/G^S40!sb+S41Q3pQ3UQ!s;+!#h&%3S!v+/4!s'$3O2S44O2S45O2S46O2S47O2S48O2S49!#4m$3kQ49!#5nH22!#5nF22!#5nl24!#5nc!uU%YQ3oQ48!u^J6!u^H6!u^n8!u^d!uU%YQ3qQ47!u^J:!u^H:!u^n<!u^d!uU%YQ3rQ46!u^J>!u^H>!u^n!$9Zc!uU&YQ3sQ45!u^JB!u^HB!u^n!$9cc!uU&YQ3tQ44!u^JF!u^HF!u^n!$9lc!uU&YQ3{Q43!u^JJ!u^HJ!u^nL!u^d!uU%YQ3~Q42!u^JN!u^HN!u^nP!u^d~Q42g01Hi!#DDc!#CQ%!$N'%2S4:Q3]!s6'Q1B!$`f$4;O2S4<O2!~G%!$X6$!#y5%!w'HT!w'HT!w'nV!w'd!#{dRp+02X!u^HX!u^nZ!u^d!#{mRp+02\!u^H\!u^n^!u^d!#{vRp+02`!u^H`!u^nb!u^d!#|#Rp+02d!u^Hd!u^nf!u^d!#|0Rp+02h!u^Hh!u^n!$0td!#|9U2l!u^Hl!u^n!$0}dA!u[$!#wv/!ufK30!ufG30!ufm32!uf`!s]%f!#z^n34!uzH4!uzn6!uzh!#z^e38!urH8!urn:!xnj!#z^X3<!ugH<!ugn>!ugj!u^&g01J?S4=!#F@]!$Fz&!s%$36O1S4>O1S4?O1S4@O1S4Ag01KTS4Bg01L?S4CQ4A!sV&4AO1S4DO1S4EO2Q3!$o?$[O1S4FQ2=O2S4Gg01LWS4Hg01M<S4IQ1@Q4CQ3VQ3pg01M[S4JQ4AQ4Fg01N=S4K!sH$FO2S4LQ4EQ2=Q!s:%!sw%MO<g01NWQ3XO1S4N!#bR&YO2S4Og01O<S4PQ1RQ3hO2S4QQ!#d,$1RO2S4R!sU'h!t~%3^Q3i!vx'S4S!s/'T!#b0&!s\$Ug01OdS4Vg01P@S4W!t,%f1O3pB0000i252Ha!wn$5S4XQ4UQ4V!t9'!t-+!x_$5S4Yf1Q4Kg01Pdg01QJ!t7'O2Q4ReS4ZO1S4[Q4SQ2[g01QkS4\O1g01RWS4]Q!s3&S7S4^Q1@!s3%US4_!s3'T3S4`g01TWS4a!s;'UBS4bg01UaS4cQ4cg01VAS4dg01VaS4e!$#I$WLS4f!wG,gg01WoS4hQ!s<%!wI%iO4g01XVS4jO7g01Y6Q!t6&Q4dO2S4kg01YXf0f2Q4KQ2Wg01ZJS4lO2S4mQ1?!s9&jf0f!uk$lO3dg01[VQ1@Q3^f1O3O4S4ni264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q4Gf0i297__arith!s<$9i2:7__sat13!s7$:i2;!s7&2!s7$;!s='<4cstr!s4$<O4O>!$eN,1\5S4oQ1@!vE%\RS4pQ2bQ!|+$\nQ1U!$gF%sp!}31O6S4qQ!$qh'3^Q3^O4S4rO4S4sO3g01^@S4t!sF&4sO3O3Q1=Q!#Pf$!#i4&g01^]S4uQ1<f0O2S4v!z~%4vQ3yO2O2S4wf4f1f2f1!sG%xO2i2=2Hx!zT$=!s+$!t#$4wQ2s!zI$=!s+$3Q!#3G`4DQ4BQ4C!s/$!~e-CO1S4y!yI&zQ4HQ!~[1Q4J!sY$y!~=&4yO2!~N'MO<Q4NQ4OQ4QQ4TQ4XQ4YQ!{z'!{h$Q!{p&Q!{k&Q!{f&Q4`!zL,bQ!{R$Q4dQ!{H$!{,&!t9%hQ4iO4Q4jO7Q4kQ4n!y}%!yq%!yh'zf0!y]%!y;%!yG/!y?6Q!y:'Q!y5&DQ4qQ!x[%{O3Q!xV,{!xV1!#mc+!xH/}!xH%|f6f1Q4x!#8X%!x:/|!x:2g01_G!x03HPO4!#5C$!#sv$g01`Y!sK=!#pU,g01an!sP841g01cA!sB81Y!so%g01dTS4}!#od,~!uQ$!s8'Q2QO2S50!t7$ec!ssCg6S51!ss,5!vF$!s8+!ss&3!ss$hDg01ibS54!#sE&!%&X,!#v\19!#vH/55O2S56Q55O2Q2:!#rM$1!%,nC!s%$3w!#wC6!t#'7Q56O2!tm$j<Q1U!|}/!#3>3p,2HLO8Q1!$7}%kRS58p,1S!|_%59Q3^O3g01l2!sqPQ58!#ui+!sq%:!sq'mK!sqK!#yH%n!y>-nb!scQ!#vO,g0207!#41Rp,2HFO:S5;Q27!#CL&:Q2;O3g021NS5<!#BS%LQ1TO2S5=!$I{$!#=+$4uQ1<Q5!uw$>!}$%5>!yY$O2Q!sa+M!%+1%2=!%@_+2=!%B,%S5?!sx6?O2S5@!sx&@!sx4N!%,'07O1S5AO1S5B!t0,5B!t0+C!t06CO2S5D!t0&D!t04O!%0k/!t'%EO1S5F!t0-F!t0+G!t06GO2S5H!t0&H!t04P!u:05A!{E%I!t,-I!t,+J!t,6JO2S5K!t,&K!t,4Q!%2|0IO1S5LO1S5M!t0-M!t0+N!t06NO2S5O!t0&O!t04R!wK1I!u7%P!t,-P!t,+Q!t,6QO2S5R!t,&R!t,4S!u71P!t,%S!t,-S!t,+T!t,6!zl$U!t,&U!t,&g022Z!$g7Gp+02PO7g023jS5V!$/G,!$%D,2BO2S5WQ4E!#75+O5g0252!t3LQO7Q!t-;!#60'5E!#5V&XO2S5YQ4E!#7Z+!t@$6A!t@LR!t@A3vO1S5ZO2S5[Q4Ep,1S!t0$7P!#3^3ds!#OB$5!sv2!tB$3^O2S5\Q4E!#;R+5!$3v%5\!s+$!s[,f0!sN1pB0124f0p,1Sg028aS5]!tX$1O6!s^/!t8$!s`0g029B!tx:>!tx9!#7h$^Q4?!%<`,5g02:!#72%Q5;O2!vR33^!#:p9!%CZ'!s8/8!#:k6!%KR,S5`O2S5a!uC$B!sh42!t7:!s28!s%M!t4I2!u36!s$qS5b!w7$<3S5cQ1=!%R}+!s3$?Q1=f0Q1MQ3U!%<^%2S5dO1S5eO3i2>1b!yG$>g02<QQ1@!si%!sl'Q5d!#GE%1=!#PS$Q1MO2!#GC$g02<nS5f!#=g2gQ!$4l%^!s7&h!s4&5:!#QA,000S5iQ5f!y_-jQ3lQ!sU,9!sU3k!#H^0!%Bu+5lQ!#Sb'2B!#Sb'2Q!#Sb'5m!s/'n!#R}%!#SM$2B!#SM+!#SG%5o!#SG/!sk,!#SG%5pQ4[Q5mf4Q4ZO1S5qQ4SQ1@!#J92g02=_S5rQ1@f1O2S5s!#JCGg02>=S5!#Hy$3O2S5ug02>`S5vg02?GS5w!sL%?jS5x!~l$u!#R~&!v&$yO3S5zQ!s-%{!#K%Ai2?4__x1!ur$!%Py$?Q1@f0!#F4$f0!s{&|!s-&}O3!u}$?f0!y~&!#RE&@!#R4$!t,&@i2A!s7&4!s7$Ai2B!s7&!#Rg$B!s='C!s=&5!s7$C!se'D!s=&!tw%Di2E!s7&8!s7$E!#Ln%8!#;<%[Q2@O2p+03WO6!#^7%!s@'1SO2Q5eO3g02@MS5~!#]H_~!$EO'!#Q/$!s7,!z7+1!%\d&S60!#Q182~Q3^!|j&3^O2S6!$FN+!sd&!}0'!sr,2!#QN'5gQ5iQ5jQ!{z25lQ5nQ5oQ!zc'Q!z\%!#Qle!tt%3Q!#Z+'!tg-4!#R#B60!#R#/@!xj%!xv/!xk/!x`%!xU04!w3'!vB&2}Q4EO1S65!#UI+3O1Q5BO2S66!w;:!w#262Q65Q5B!w0&!sb%7!w'~!w'>64!vx,!tW%8!vsD6!vscO@g02AbS69!#V0%2~g02Bo!#\??6:!#VQ$6;!s['!vu&!s?&O2Q!|pd4A!|k,4A!|f+4FO2S6<!|a?61!#fM$Q4L!x7~!x7?!|1%g!x+D<!{yj4AQ!{l'4F!yR&=!#^/9!v8&!{]&!{R~!{R@4gQ4hQ!{GF=!{GeQ69Q!zh+4A!zc/!#dD$F!s+$!#qhGa!#qhGa!#qhF!#qP%KQ1Mf2!%o2$!#qwEc!#qwa0124!#Jg%!#H~'Q!#Jn0Q5^Q4?f0!#Jh'4Q1Fp+03]!#J^0!sN%Q1FO5g02DHS6>g02DiS6?g02F7S6@!sR+g02GCS6Ap+03_g02HMQ1@Q2YQ1@!#D+$YQ!%[U%!s9%!$9q%!s=%!#E4+!s5$!#`L,!s6$!#_g,[!z-$!%]e/6Bg02HjS6CO3S6Dg02J7S6Eg02K@S6FO4S6GO3S6Hg02LJS6IQ2]g02MXS6Jg02NJS6K!#tR/!s%e65O1S6LO1S6MO1S6NO1S6OO1S6PO1S6QO1S6RO1S6SO1S6TO1S6UO1S6VO1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fg02OXS6gQ3^O1O4S6!w8$6?Q6IQ4lQ!uw$PfS6i!#Mm&!%sU$6jQ6fO2S6kQ!sb-l!sb%g02R4S6mg02SBS6nQ6fQ5!%tn,5!un$o!so%pO3S6qQ6nQ6KQ!tm%rQ2=Q2BO3S6sO2S6t!s}+TNS6uQ6fQ2BQ4EQ!w]%!u@%vO1S6wO4S6x!u8,2]Q6JQ6w!ts/y!sE'!so$5X!so-!sj$zO1S6{O4S6|!so4{!so/}!so1Z!so&!w-%~O4S70!sg4~!sg-71!w12Q6iQ6jQ6~O2S72!sP/3!sP'm!vG$~Q3^Q2NO3S74Q!vB$75!t[-!#E+$EQ6fO4S76!tS/g02U\Q6f!sB&7!s\02=Q4?Q6gQ1FO1S78O4S79!sd2VNQ6gQ5ZO1S7:!tq/;!tq1!s?%Q5!%y>11Q!#Td/7<O3S7=!u:&>!t\-!sf,4E!t@$bO1S7?O4S7@!vt4g!#E]'1S7A!td/BQ2[Q6?O1O3S7CO3S7DO3S7EO3S7FO3S7GO3S7HO3S7IO3S7JO3S7KO3S7LO3S7MO3S7!w-$OO3S7PO3S7QO3S7RO3S7S!#;}Y!#P44Q!#O}+g02W@S7T!#<$8!#?ZD5u!#<?%S7UQ2qQ4c!sz%dS7V!szU5uQ5vQ63!sz&O6S7WO8!#=B:!#PN$S7XQ1@!#C3$f0O2S7!$~X%f1!#lT%2XHS7Z!#T:%7[!#:h,?S7\f0!#8='fVO2!#>:^!%a^&@g02XeS7]Q6G!#4g$7^Q!s4&!yC&2S7_O3O1eQ!#:R,!sG$hO4eQ6>!z1$HQ6lQ7RfF!#o0%!sj&kO2Q7_O3!sc5l!sc1tQ7Q!yLN!#wO$!#VQ4Yo!wc$rQ1@f2O2f!#BY'O4S7`!#B^'!y\9g02ZMS7a!x|Vw!s+$!#Vn$!#WB$!&0y%2S7b!#K~&5O2S7cO3S7dQ7c!x^$[1S7e!zY/f!t7H!#Wy&3xO2O3S7gQ7eQ7d!zK'7!{F'Q!uC^!t2'6p!t2%hQ7e!u_07b!#Y<$7iQ4iO3S7j!#F0'!t,E7i!sc&k!s}-!tA'5ZO2S7lO3S7m!uJ+!|lCi2F4__x!#CN$!#F5$@Q!#yY,f1!wH&n!s-&o!}:%p!sH%f0!vl$S7qQ7n!#mI$!sb&f1!uz$S7r!so&2!#[4$7s!#`#$7tO!$mM&7s!sA&u!s^%!u?%vO2!#^c/?!s+$F!#[j%!~2,9O!#[B$9i2G!#Zl$7!s7%Gi2H!s7&!#[u$Hi2I!s7&!#[^$Ii2J!s7&!v9%Ji2K!s7&!vD%Ki2L!s7&!#[i$L!~h&!vA+7^!u^$!s1$!}t%rO2S7w!u\&x!u\,w!u\&y!s]&5Z!#Gy$!~D5t!~D1xQ7Pg02[XS7z!#GR,!#oP0!s0,f:!#KM%!sB,!#_i&!sK-0O3!#I2%!#9lu!#8TF!}u+!#8MB{!u5+f0!u,%!#8$$|f0!#rG,!#aj%!s+$!#8#T58!#I{-!$zY$dQ2=Q3V!#[Z$7}O2S7~O2S80O2g02\hS8!w;-Q80Q4B!#uN,!$+Q,8!#SN$!sQ-O2S83!#O9$!sC3!tK/!yY$84O2S85O2S86!tH$]KS87Q82Q83!s+$6g02^4S88!s4$2Q4Kp-0Q82O2O3Q4H!~2&3p!v_$!$07%3!#8[%g02^ZS89Q3p!$5|$O1i2M1y!sM$!&%B$3S8:!y}7!$4R&!u_,Q80Q85g02_8S8;!tF&!s%/2P!tR/!s19!sJ$!t#$K!tn%_^S8<!t|+`AS8=Q2P!t|&4O2i2N1m!sc$Ni2O1n!s1$OS8>!vf$R!#cx&RO2S8?Q7~Q84Q!tl81d!tlE!sJ$!tl+Q!tg'Q8=Q1d!tb,!t]%!tX'@!x:%Q4MQ7}Q2=g02`eS8A!#YC%!s%%3VQ3V!tD:4I!#fT&Vf0O!#T+&3S8B!$8l,S8COBOBS8DO<O6!~4O!z0$!y}%E!#oZ+84!#^a'85!#oZ'8F!s/'G!#oZ/84!#oZ38H!#oZ/!sk,!#oZ%8IQ4[Q8FQ5qQ5mf7!#o`$8J!#3dD!#?o;aJS8K!#4$77U!#4BC4hg02anS8LQ!#ho'!yM%MQ1<O3S8N!#?W&8O!#>l,!t@:!#H'B!#@P/8PQ8OO7S8Q!#G5C8R!tg$YQ7YQ3pf0!$83$8!%yT%!w2$f1O2S8T!~3$!$&J%S8U!#G>/8V!#6<-fW!#G?/E!#6DRi2P!#pW%!sg%Pi2Q!s7%3!#_S$Q!#6f$O4O3O6O8Q1vQ4]!&&a$8WQ8W!#]U&wQ8WO1S8Xg02bQS8Y!$%~,M!#<R&Ap+03`Q6DQ6EQ6FO4S8Z!#HU$8[Q2BO2O1Q4EO4g02cWS8\Q8Wf0O2S8]O3!#I6'd9S8^f0O1Q7]Q8ZQ6wO2O3O2i2R2bs!w2$R!#=26x!#=20yQ7O!#<0Xp-0!{MX!z-;7Ug02e6!sB7f3O6S8_O7S8`!#Fc+!#N8Ci2S4__p!#wn$SS8a!u%&!z:$!yz%bQ!#N-0!s+$SS8cf0Q5!yw/T!#C+&!yqS!yO%!#N8'!#BC&w!#M9%!#Mx6y!wi1|Q7NQ!#Ap/!$1$0!s0,f9!#Ap%!sB,1!#Ap&!sK,!#Apb7{Q7|f0!$2Q,!#@Jc!t~,80O2Q81!s80!#@#/!$D]-8dQ!$D]/!#@#$e!#@#%!sC35O2S8fO2Q87Q8dQ8e!s+$fQ88!s/$d!#?_&d!#?_A8:!wB7!#v-&1!#?51Q!#:nS8EQ8GQ8HQ!#9W0Q!#9P$8RQ8V!wD/!#Uk1E!wLXP!s+$!#5<5!#54-8XQ!#5#48[Q5X!#4a'Q!#4R+Q!#4M0{!#4M$!#4G<|!{\1}Q7M!z_Z8aQ!}w%3!vD-S!}wr{!}w>}!uA070Q7L!}w1!$:i&p,1Sf8!}k%!$;a$!}e&!s?$!}_j!$:H$!us`!$Kn%!}S&!s2&!}M'lQ3p!sE+S8g!#=_%!s=,!}/$h!}/%3lQ8g!s+$hQ88!sL$l!}/&3l!}/D!vR'!|{%!uO$!|uz!#:xn8P!#Z}PmO2O3S8iQ7eQ!#CS$8MQ10Q3gO1O3S8!#Yh&S8k!#CM-!#BYC!vv$!#BA&!wr$l!#XT+mO2S8m!%Fq$8nO2Q!#BO0!y]%p+01g!#3u~!#3uGZ!#3uE~O2S8o!#3x?70!}]11Q7K!|x[XQ7\!vA%!#Ea1!#3od!u@$p!#3r:71!u;13Q7JfG!sh072!#ee:73!sc15Q7I!#4;0!#[m&!#z1$NO2S8q!$A,&=O2S8r!#[f$5df0!#|M'4!#fQbQ!#f3C!#ci:!#dxB!|c%!#dby2N!}o%s!t2$!#dFH!#d8%u!#cwK!s+$!#co,!#cP$8m!#cF5!wv%tQ!#c1&7uf1!#bs?!z~$:!#;o/G!s+$H!s+$I!s+$J!s+$K!s+$!#b+'\Q!$M$-!#b:&8p!tR$Q!#a|&!#aq$8pQ3^!#aq975!zP16Q7H!#;e1!#3'Af1!~z=!$NV'!~u-!zp&!#=5,p!$O+1!#f%+6!$/F&!s@+!#H+&!sI+!#H'j!ty+!#H&c!t{+!#H%&!s7-!#=Y&uQ3p!sO1S8u!#=^%!sB25O2S8v!#=c%uQ8u!s+$vQ88!sQ$u!#=c&u!#GlD!w#4!#^&&!ur'2S8w!#=u~!#=u~!#=u+!#q^$!#=L,x!#=LV!#=B$7q!#=8%y!#=85!vW+p+01S!#=={!~K1!#=KGo!~P%!}O<8[!#=@@6!~t17Q7GQ8w!#;+&^Q7^!#:|67!s\19Q7F!#HU0!$6l%Q1Ff0!$:Y0!w<%F!~,d!$JBe1FO2S8zQ5vQ8z!$=tB!u/'Q1FO3!$>#`Q58Q1F!#mc3?O1S8{O2S8|O2S8}!#3Z%FQ8}!#TV/!u,%~!~W$FQ8}O2S9!%8w%!s<+!t&/1fO2S91O2S92O2S93!#TW%~Q90!s+$3Q88Q8~Q8~!#TW&~!#3iEFQ1F!#3]&FO2Q8}Q92Q!#lL^!#k_'8?Q8|Q91!#kT_!#j{-8{Q1fQ!#jvM8B!{#$f!uW'fO2O<OBOB!#6&E!#jT$91O2!#jQ+9!$St+9!#>f'S94!s/%!#jN/91!#jN2!#jK/9!#?M05!|/994!#75%!|5C!#hq\!|A-!#DF?zQ4h!#N'/1:O1O!$1_'!}$>!{65B!sc$S95!#@s$!}=0!#MF~!#MF7oQ2=!#6y$?!#MF=78!#Z=A79!#6K0;Q7E!#5j~!#5j:!xD%7l!#5_B!#ac%Z!wE2!#5\T3]Q7_!#M`&:!#F38;!v:1>Q7D!#LqP!#?rT!$3vcuQ7cO3S96!s-&7Q7e!#L6&:O2!|DH!$1-%7O2Q7eQ96!#Mln63!t,&7<O2O3S98!$2Q,z!$3B$99!$3BH{!sa,!s}+5`!s}%:!#N8KQ1!$2x00!$2p$9;!%,/057Q9;!#NI/Q3^!u<$S9<!sa&!$wS%9!$%Y%9>!$04'9=!sA&?Q5a!#Nk2!#Ne%fP!#Cb/!#NaI!$1g'_!t[$!#NS17_!v0%!{F8>!{F1@Q7C!#B#0aQ4EQ5bQ5bf4!#nA&bQ1!#n:'b!#B#~!#B#J5bO2S9@Q5vQ9@!#B#H!uI$!#B#f5b!#o@+b!#o93!tg$AQ3p!sN'S9!%r/%!s<,!z%$C!#AK$9AQ9B!s+$CQ88!s/$A!#AK%9A!#n|EbQ5b!#nn&b!#dpz!#=j|!x+-!sS?9@Q4hQ!$%''!#=Z@!w/+!$#U$!#=J~!#=JC!#cI%!$Gp&!}O%!#cwA7?!#=WB@!}{1!$O1'!}Gz!$M5V64!$M51!#LVB!$n2%3^O3Q!$Lp&!}cb!#eU17A!#rF<7BO4eg02f@!vs%O2O6!s$Eg02faS9D!sq0!$T1%hQ7SO3O4S9EeQ9Eg02gn!s?$!tG-8ZO!$Wf&7B!s/'!$Ts&!$UK'!$V?'!$Vq'!$WD'!$Wi'!$X4'!$X_'!$Y:'!$Yb+!$Z5'!$Z]'!$[8'!$[`'!$\@%Q!$]H&Q6h!yt'!$ap-!s$;S9Ff0O4Q!v2/8ZQ9FO4S9GeQ9Gg02iBS9H!wa$!$yz&aQ2FO2S9IQ!'XO$Y!sD3HO2S9J!'F429K!sQ6@O2S9LQ5eO3S9MQ4VO2S9N!${B$_Q9HQ9KQ9Np+03^!s4$MQ4Vf5Q1KO4O4!%Ei$!sx%9IQ1M!$1\+a!$1\-9OQ6fO!$hh'!sW&J!sW&9OQ6KQ6dO1S9P!sL4L!sL+g02i]Q6rQ6gQ2BO1O2S9Q!sV&4V!#=Y$S9ReQ9Reg02jkQ9O!u\&YQ2a!$2\$l9S9SO2S9T!%Q?%9SQ1JQ6fO4Q2YQ!s=0QQ9P!s=6RQ9Q!'DW$9T!xV'S9UO3S9VeQ9VQ9!%x5$!#xV'1!%GXH!s%~!s%12!%I\/!s$uS9WO1S9XO2S9Y!#=e$!#>1'2CO2S9ZQ3pQ2CQ!sJ%[O2S9\!sM&4:!vU$!$k|%4!{O$]O2S9^!sn'!#en0!si%_O2S9`!sH&!$H$2!wF%9W!tj%aO2S9bO2S9c!sV'!$/W1!sI%dO2S9e!{x&fO2S9gO2S9hO2S9iO2Q9HQ3lQ9Y!#9=X!$8Sr8PQ8_O7S9j!#e8+P!#paGSS9k!$8-+8lf!|g$lQ8T!$8-59mf0Q3n!#{Y+!$,2`!vY~!vYN_Q8kO7S9n!vY+!#Ml@u!%&;+!z<%o!#iX&9p!w9I!w6+f1Q8nO2S9q!$C:$!sv%r!w@5f0Q3l!w=jO4Q9HQ9\Q9i!s/$ZQ9[!wQ~!wQN!#me@c!$Ga09s!{Y&t!w~I!$HI%!#^V&!wpRQ3]Q55f0O2S9u!|2%v!#a&&=!#yQ5!wx$j!#yT$+01k!|8~!|8~!|84!|$C!#rO/9wO7S9x!|eJzQ4hQ!|Z+!|WU3]f0!#s'$9yO2S9zQ3pQ9=!|b$!we9]Q55!%>w$2S9{!wrk!|m&^Q9hQ9HQ4:Q9]!#K2Y9kQ9mf0Q4<!%4S'+01M!yb~!yb~!ybW!#6d$4;!#_~'!#_I,!#7KFg!yda!tG$2!#7A$4F!y]:4:!wcn!yS&`Q9gQ9HQ3uQ9_!ySb3z!#{f1!#=J~!#=J~!#=J1xO7S9|!x}+!#<jWyO2S9}Q!#<`:u!vXo!xI&cQ9fQ9HQ82Q9b!vl~!vl8`!#DLU~!t=&8b!#DB8:0!$UJ2W!yy~!yy~!yy5O!#3uQ!#DB$a!#4\+!w%I:1!zS0S!#3y&9a!#3y6S:2f0Q4~!w7m!zX&eQ4V!zX$dQ9d!#3{Z~Q!x~%!$PQ-V!x~~!x~<Q:1Q!vH$52!tYmO4!#XI'!#XO,!#R;%g02mGS:3!#XQ%b!#XQ-:4Q6bO2S:!%GC%:5Q9XO2!#R|1:3Q:4Q6cO2S:6!sO&6!sO>dO2S:7!sO&7Q4F!sO;eO2S:8!sO&8!sx>vO2S:9!sO&9!{2%!sO8zO2S::!sO&:!sO'!#Y~&!#Z+%:;eQ:;eg02nQQ:4!#Z#%4IQ1@O2S:<Q2c!$'z%6bQ9XO4S:=Q2YQ!s@0c!s@&>!s@4dQ4!vz$?!s@4e!sZ&@!s@4vQ9aO4S:A!s@4z!s@&BQ2[Q:<O1S:C!#`</:DO2S:EeQ:EQ1KQ4VeQ4Veg02o`!xa&c!xa-Q:CO2S:FeQ:FQ9Hg030oS:G!#d+,!sY$d!y<0HQ2cg032=S:IQ2WQ6sQ2]O4S:JO4S:KQ1YQ!si/!sV$Q!sQ&q!sQ&LO4S:M!sQ?74!sQ&NO4S:O!sQ@=!sQ&PO4S:Q!tO@nQ6rQ5Z!%Ai$:RQ4lO4S:SO4S:T!s_E!#^d'2MO1S:UO1O1S:VQ5ZO3S:W!st&!xD$Y!stH6oO1S:ZQ:VO3S:[!sg&\O4S:]!sgE95Q:!tH$^!s_&_O4S:`!tHH:UO1S:aQ95O3S:b!sg&cO4S:d!v#I9O1S:eQ:aO3S:f!sg&gO4S:h!sgE2=Q:eO3S:i!s_&jO4S:k!#]a$:lO2S:mO2S:nO2S:oO2S:pO2S:qO2S:rO2S:sO2S:t!#]z%!~S$8!s>$uQ3]Q5d!$t#$:v!#=>~!#=>5!#U>P!$%Y'S:w!#<uJx!tj&!#U0+>O2S:y!#<r6z!#U60mO3S:{!#9Q^S:|!vo~!vo8!#THJ{Q7e!#yF+S:}!#H8O9zQ3]Q9?!yM&~!#H97!#T,,mO3S;!%\|b!#:M'!#yM$:H!%6]$;!%rv%;2O2S;3!sJ$UQ;!$,m$!to%;4O2eg033IS;5!s_$sO2eQ2Wp-0Q4t!|x&:JO3g034TS;6!}B04o!sH-S;7O4Q!sm%;7O2n010!s#$20101eQ:KeQ9HQ:MQ:t!|{,5[!$/<'!#i]'6p!tn&!y:~!y:8j!}'O!%>~+!y7P!$d|$^Q7v!#ZH:!#Qy0U!#J~~!#J~s!#QZ,!#cf@h!|u0!vaQ}Q3]Q7r!%xo2!#R&;U!#G-d!|p5fO2S;8!%@-%!|j'8!zz,O2e!{s&6q!|b7LO3Q!|]<LO3S;9!|],9!|]6M!|]%OQ:s!$^;1!$U^&8q!~D&:!$]X'!#r#$;:!#Y]b!#o|'i!z]~!z]v!#o]I!$et$!z]Zq!wB$t!z]>l!v\jO4!$Y^2!zf5~O2S;;!$d{%!zf';!$eI$!zf174!zf7N!zf?NO3S;<!zf,<!zf6O!zf%QQ:r!#8E,aO2S;=Q3]Q9<!zd&>!zSZ!$>4_!#Aw%!$Cg&!$3R;;!%oxa!uR~!uR<!$G4$!{++!uR=>f!#?iu!%[&';?!$Dd%!z<'?!$E2$!z<2=!z<7P!z<?PO3S;@!z<,@!z<6Q!z<%TQ:qQ!$-&%!tv'2C!%SK$;AO2Q:v!%>Y'!#O<$2S;BQ!&\a%35^S;C!tT,1MQ;AO1S;D!$<^$4lO3S;E!#@?ZQ!#`Yn9sQ9wO7S;F!#d,+!%BZ\!$M`&7!uX$G!#G<&;HQ:}!$L{H1YQ9uQ9yO2S;I!wF09=!wF&JO2S;KQ:~!$L77!#GM$2S;L!zb_Q9HQ;BQ;!$W6~!$W6;7l!vk$y!}?DB!}?ag036^S;M!zh,;AQ4E!#Qr~!#Qr@;H!#QEI;N!#QE+;K!#Q:5;OQ!#Q%`!#P~~!#P~^!|p$;G!$WR$;P!#?^US;Q!#Q4/3UQ;JQ2=!#6a%!vk7RQ!#Q'`Q4Bg0383S;SQ2!&<B&EO!&^2'3!&E&&;T!&/6+;SQ3VQ3]g038M!s]+!&7y,!&fC3!#>H~!#>H44Q7e!&fYE;T!#;tbS;U!&f@+;AQ4vO2S;!&2I$v!x,$AQ7}O2S;WO2O2S;Xp+02Gf1g038oS;Y!sa-uQ1<f1O2S;ZO2S;[Q3pQ;ZQ;WO2S;!'7j%!s<+!t%%2=!#i$%;]Q87Q;[Q;\!sJ3!$o4-=O1S;^O2S;_O2Q89Q;[O1!$V;@;ZQ;Z!$V;%!tg%`Q;WQ;_!$om83U!$omD!sJ$Q!%\C73U!%\C9;aQ;A!vE$!tX%AO2Q7}Q;^Q8C!$of$f0O4Q;]!#=N\!~{6!%3^D!#=#V;GQ7eQ7b!z]+!#9g?bQ4hQ;P!$+w4!tIW96!tIT97!tI+S;b!#4vG!%3u&!#>a%UQ5|!#>^%cf1!#xt&3UQ;c!#3a%d!#qe&3]Q7nf!$-;%2Q7o!{D%e!#5P3Ff0!|@&<O2!$dT$:O3S;f!~-_i2T3Hx!~q%TS;g!zB&!&p|%O8!#v82!u:$!%qv%;hO2Q;!'25%!#EF&Q!#EA2hO1g039VS;iQ2AQ2B!%@+%!#EP%!#Gl%!#GL0:RO4!#Gu4S!#Gu>SO3S;j!#Gu+j!#Gu5T!#Gu$YQ:p!#Gu5:VO2S;k!#8V$;A!#IX%!sL&!#oE$2S;l!u]:kO1S;m!#Gx-n!#Gx~!#Gx4!#GYp!$%W$!v1%oO3S;p!#Gd'q!~IG!$br,!#H6F!#H'4!tI%rO2S;s!wW$J!wW&!{~/Q!#G}elQ;n!#=H~!#=H:;oQ!$x5G;l!#Tja!#Gx/k!#Gx~!#GxDq!#DCJt!#Gx,s!#D36u!#Gx~!#Gx~!#GxGp!#Gx%v!#GxWw!#Gx3r!#Gx@x!#Gxb!#DB/k!#DB%y!#DB,k!#DB%z!#:|${!#DB%Q!#D=+k!#BJ%|!#D3&zO2S;}!#9T%|!#Cg,k!#D3,~Q87Q;|Q;}!sJ3;^O2S<0!#C{%|O!#C{G;`Q;zQ<0!#Cp_;a!tN$k!#C?&k!#C?9~!#C?~!#C?jp!#C?Tv!#C?4!#A|]:VO2S<1!#A|/<!#N_%<!xt$Q!#Ac6Q!#AN`!s+$TS<3!#AGI!tt%4!#>{%h!#>{,!#>p:<4O1Q!#AJ$5Z!sf$!#AJAW!#AJ6X!#AJ>XO3S<5!#AJ'<5!#AJ5Y!#AJ$]Q:o!#AJ6ZO2S<6!uM&k!#AJ1!u,%S<7!uX:6O1S<8!#AJ,<9!#AJ~!#AJ~!#AJ,!v1$:O3S<;!#AJ&<<!|TG!#AJd!tI$!{_$>!wW$r!#AJx<7Q<9!#AJ~!#AJ:<:Q7eQ;o!#AJB<7!#AJm<6!#AJ~!#AJC<<!#=mI<?!#AJ+<>!#=]5<@!#AJ~!#AJ~!#AJF<;!#AJ$<A!#AJV<B!#AJ2<=!#AJ?<C!#AJn<6!#AJ$<D!#AJ+<6!#AJ$<EO2O2S<F!#AJ3<6!#AJ$<G!#@h%<EO2S<H!#7$$!s<+!sr%!#AJ'<IQ87Q<GQ<H!sJ3!#AJ$J!#AJ$<GO!#AJJ<EQ<J!#AJb<6!u}$K!x;$6!#AJ8<I!#AJ~!#AJi<;!#AJS<A!#AJp!y+$K!#AJ0K!#AJ%L!#AJ~2TS<M!#AJJ!tt$N!#>{$<4!#>{,!#>p;N!#AJ':V!sf$!#AJA[!#AJ6\!#AJ>\O3S<O!#AJ+O!#AJ5]!#AJ$`Q:n!#AJ595O2S<P!uM&6!#AJ0!$Jk$2S<Q!uX:PO1S<R!#AJ-S!#AJ~!#AJ~!#AJ+!v1%TO3S<U!#AJ'V!|TG!#AJc!tI%WO2S<X!wW$=!#AJyQQ<S!#AJ~!#AJ;TQ7eQ<!$1ZC<Q!#AJnP!#AJ~!#AJDV!#=mJY!#AJ,X!#=]6Z!#AJ~!#AJ~!#AJGU!#AJ%[!#AJW\!#AJ3W!#AJ@]!#AJoP!#AJ%^!#AJ,P!#AJ%_!#@Y$`!#AJ4P!#AJ%a!#AJ&_O2S<!+a\%!s<+!sr%!#AJ+cQ87Q<aQ<b!sJ3!#AJ$d!#AJ%aO!#AJK_Q<d!#AJcP!u}$!#AJ$P!#AJ9c!#AJ~!#AJjU!#AJT[!#AJo!#8W$e!#AJ0e!#AJ%f!#AJ~2TS<!#v7J!tt%h!#>{%N!#AJ-!#>p:h!#AJ+Z!sf$!#AJA^!#AJ6_!#AJ>_O3S<i!#AJ+i!#AJ5`!#AJ$dQ:m!#[n6aO2S<j!uM&P!#[n1a!um&k!uX:jO1S<l!#AJ-m!#[n~!#[n~!#[n,!v1$nO3S<!%>4'<p!|TG!#[nd!tI$qO2S<r!wW$W!#AJykQ<m!#AJ~!#AJ;nQ7eQ<T!#AJCk!#AJnj!#AJ~!#AJD!%-tIS<s!#AJ,!%-m5S<t!#AJ~!#AJ~!#AJGo!#AJ%u!#AJWv!#AJ3q!#AJ@w!#AJoj!#AJ%x!#AJ,j!#AJ%!+$A$<z!#AJ4j!#AJ%{!#AJ&yO2S<!,AK%!s<+!sr%!#AJ+}Q87Q<{Q<|!sJ3!#AJ$~!#AJ%{O!#AJKyQ<~!#AJcj!u}$!#AJ$j!#AJ9}!#AJ~!#AJjo!#AJTu!#[npaO2S=0!#AJ/=0!#AJ$=1!#AJ~2TS=2!#[nJ!tt$3!#>{%!#v:-!#>p:=3!#AJ'95!sf$!#AJAb!#AJ6c!#AJ>cO3S=4!#AJ'=4!#AJ5d!#AJ$hQ:l!#AJ6eO2S=5!uM&j!#AJ1e!um&6!uX:5O1S=7!#AJ,=8!#AJ~!#AJ~!#AJ,!v1$9O3S=!#Wv&S=;!|TG!#AJd!tI$<O2S==!wW$q!#AJx=6Q=8!#AJ~!#AJ:=9Q7eQ<n!#AJB=6!#AJm=5!#AJ~!#AJC=;!#=mI=>!#AJ+==!#=]5=?!#AJ~!#AJ~!#AJF=:!#AJ$=@!#AJV=A!#AJ2=<!#AJ?=B!#AJn=5!#AJ$=C!#AJ+=5!#AJ$=DO2O2S=E!#AJ3=5!#AJ$=F!#@h%=DO2S=G!#7$$!s<+!sr%!#AJ'=HQ87Q=FQ=G!sJ3;^O2S=I!#AJ$=FO!#AJJ=DQ=I!#AJb=5!u}$K!x;$5!#AJ8=H!#AJ~!#AJi=:!#AJS=@!#AJpeO2S=J!#AJ0!$ah$S=K!#AJ~2TS=L!#AJJ!tt$M!#>{$=3!#>{,!#>p;M!#[n+a!sf$!#AJAf!#AJ6g!#AJ>gO3S=N!#AJ+N!#AJ5h!#AJ$k!%P0%1YQ!%>K$=5!#A702!#=%&O!uE98rO1S=P!#A7-Q!#A7~!#A7V:w!{SG!#@IW:y!vS$<!#@3yOQ=Q!#@3~!#@3:4iQ7eQ=9!#@3CO!#@3m8rQ4EQ!%Ak~!%Ak`wQ1@Q99!#=9%R!#=9WS!#=929>!#=9@T!#=9n8r!#=9%U!#=9+8r!#=9%V!#<H$W!#=938r!#=9%X!#=9&VO2S=!&+7%!s<+!sr%!#=9+ZQ87Q=XQ=!sJ4!#=9$[!#=9%XO!#=9KVQ=[!#=9b8r!u}$!$kf$r!#=99Z!#=9~!#=9i99!#=9TR!#=9o!#<z$\!#=90\!s=&]!#=9~2TS=^!#=9=!%J#$=M!#<~-!#:_9;2!#<~+!#t5$!#<~Ai!#<~6j!#<~>jO3S=_!#<~+_!#<~5ke!%bf1!s$,g03:!t%1!%_\$!t+$O2S=`Q:JQ2YQ=`Q:L!s/'N!s/'P!s/'S!s/'X!s/'\!s/'_!s/'c!s/'g!s/'jQ2[Q=`!&@N:S=aO4S=beQ=bg03;Ep,2fxQ1Zg03<WS=c!'zE9zO1S=d!&8s/=e!uO$WQ2]!s/&4l!s83!s/5!sJB[Q2W!u27S=fQ2YQ1wQ9SO1Q8\Q9S!'Dz$!s<5{!s<8~!s<8f!s<778!s<8?O2Q2[!s<'!+#B1=gQ9UQ:DQ=ap+03eQ6BQ6C!%b7$Q1~!++Z-g03=kQ6gQ22O1S=hQ2Y!tZ$K!+:'%!s4+!-<u'=i!s<'r!sE,4>!sS/4?!s40@!s40A!s40D!s4,~!s=,65O1S=j!s7'f!s/&9P!s8'gg03?:Q1!-vS'=k!so+78!s/'A!s/'?!t%-R!tN/6S!s40TO1S=l!s7-UO1S=m!s7-VO1S=n!s7-WO1S=o!s7-X!sx0Y!s40Z!s40[!s40\!s40]!s40^!s40_!s40`!s40aO1Q2[!y'%3!s$aS=pQ2Yg03?XS=qg03@dS=r!%b2%4EQ=o!&FN$=qQ!s=%:e!s=$n!s=3a!s=$m!s=295!s=$l!sT3Z!s=$j!s=3VQ!+$X$4EO1!sB2!+$t$=i!&Gn$=q!uq3S=sQ=dQ!%lQ$!%mj'!%mY'!%mH'!%m7'!%l~':BQ!%m/12~Q9a!tN%!s=0!%1c%!sB736!s=84>!s=9?!s=9@!s=9A!s=9D!s=9E!s=865!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=%!%u20!s$c!t4$IQ6s!s/'q!s/&74!s/'!};%IQ:R!s/'W!s/'[!s/'^!s/'b!s/'f!s/'iQ2[Q:I!~G5t!tR/!#@v$:IO2S=uQ!%o~$!tK%6s!v&%!s=04!s=86q!s=&[Q=u!t?'Q=t!t/&!s%%9SQ1@O2S=vQ4!t=$wQ9SO2S=xQ2cQ!s4$!s/$vQ4IQ2c!sV%!+2n,O4!#XS$7?!tO&!s^A~Q2=O4!&z&$78!sYJ3^!t4'!&WF&!sYBfQ5Z!sY+~!sYKX!sY+{!sYJ2B!sY+w!w/&x!xH29S=yQ9FQ4KQ2ag03B0S=zQ4]!&^[$2S={!t%$!s9+Q!sU$O4S=|O2Q1?Q={g03C?Q1ZQ=cQ=eQ4lQ=fQ=gg03DFQ1~!#Ag%3W!tc$BO2Q=aO5Q!&_f&8Q=|O3dQ4mg03EXS=}Q16!'@\$6f1!+n%$1?Q16f2O1f1f0!&h-'4uf3!,0[$u!-y^$O3S=!%o]%!sI,2f1!sI%2f0O2!sc&6f3O1!sA$!+G>%S>0Q=~!sB&4O1!t$$!sB&g03F6!,,|%3f0n20!#JE&12!s-%0i2U2b!#Lg$Ui2V2b!'ej$V!s+$OS>1Q!uM4>!#N<$U!s+$V!s+$OS>2f0Q1<Q20Q1MQ1~O1S>3!'/d&~!w7%!uM$!sK%!uO$Q1<Q>3O2O3dO4i2W1!&vh$Wf4f3!u+&L!+Kr,Yg03FZS>4!&%O%f!&%O->5g03GeQ=yO1S>6!w3%YQ2V!#Nd%!/#Q$3Hog03J=Q9Ug03KKO2Q>6O2O2Q2]O3S>7Q!&cD&!wD%S>!+_W&!-%Q6!t`$LTS>9!#Md+>5Q=yO4!+Md4!-'T2!sA&!+h}$7]Q!u7$M^!u7&:O2O1g03NfS>;Q>5!s`%g03P3!sH&<O3!so$!#Pe$!#Qr%2O!,a;-YQ!vJ+g!vJ0=Q!v@0!um+!ud+i!ud8Q!u_0=!u_:g!u_C=Q!uU%Q>;Q>=!su'!uF9!+QaIi!tB1S>>!+Qd9i!#Tk$!+QdK!+DP$>?O3S>@Q!+QkFk!yN%AO!,P$]!x'2i!x'0B!x'=!tD4!wz3B!wz/>>!wb5B!wb/B!wb;!tl0j!tl0CQ>6f1!tl5!v>+l!yqFC!yq:j!yq:1!u5'C!u5/C!u59!yiJm!yi3D!yi:m!yiG!ySJo!yS%E!yS_!w_+l!&8z->6f3!w\51Gf6f1O2Q!tA4!wY2!sx%m!xY0F!yc0D!wT+4!wT'F!wT/F!wT;!t`47!t`$!v/$40!yDE!ti%n!ti0G!yW:n!yW:5!u%'G!u%/G!u%7!yUI41!yU3H!yU941!yUm43f!,]%a!wP29!wP-2!wPJ41!wP0I!y;0H!w8+8!w8'I!w8/I!w89!t572!t50J!x_942!x_:9!tM'J!tM/J!tM5!x]J5!x]3K!x]:5!x]n7!x]c!vt54!#3:-!x$/K!vY+<Q!&|u,45!wM0L!vl/L!vl7!vW3!-1s1S>M!t7+=Q1M!#ba$>Ng03Q<S>OQ!s%4!sc&;Dg03RDS>!$n@$uQ1!,8/%46Q2T!uz&3Q;mQ!sH8>!sH+<8!sH8!,8s$5B!/E|$>Q!sV,R!sV?F!sV&R!sV,l!sV?I!sV&S!sV+=7!sV?M!sV&!uX,=P!sV?P!sV&U!sV+!w_%S>V!#u9+!x`%!wO2!x`+6!x`0WQ=h!x`+W!wS&=s!x`>7!}I:>Q>NQ!xP@!uO67!xKD7!xKD7Q!x=C7Q!x/C7Q!wyC7Q!wkC7Q!w]4!~9%ef0O1Q>VQ>1Q!#M~'3Q>N!#Mv%!#Im$!#Mv-3!#Mv+NO!#Mv$!#Mq$!#8&&H!sM$2!,@t&<!sj$dO3Q>NO3Q!,5r$>N!sQ$!x-39!x-:@f0!x,T9!x,D9!x,D9!x,D9!x,D9!x,D9!x,D9!x,7012>f1Q23f0O6!vj58!vj:?!xN$!vkR8!vkD8!vkD8!vkD8!vkD8!vkD8!vkD8!vk6+043Q1Xg03SAS>X!,&R]!s['2dsQ;A!tM6:!vi&S>YO2S>Zf0!$98w!$2>@zQ7eQ!&+m'!$8PD3]Q5|Q;cO2!$%T$!,9j1!$%TXS>[Q3]!,Z0+VO2S>\Q;AO2eQ5cQ4I!vZ$I!$'L%;A!+Op'S>!-S6$!#?X%O!v`~!v`:!%~W$!+ZlI!v`&;df0!v_p!s{$W!v$&eQ3WQ1xQ>ZO2g03TWS>^Q4EQ>YO2O6OC!/eBN!~l1ZO3S>_Q>_!,$v$<Q!|/`!#3pA;!#3p,S>`!|W&k!sP9>!|W%aO2S>b!|W~!|WCp!|WR<1!|WrcQ3]Q>\Q;k!|J:k!|J-d!|J~!|JHv!|JU<2!|Jwz!|J3bO2Q!|E&a!|EXQ>`Q;mQ>bO3S>eQ>e!|Bk!|EB<!#=7C<!#=7,S>f!|g%<6!sP8!#=?$S>gO2S>h!|g~!|gB!%\}'!|gLK!|gri!|g&<6!|g9<6!|g-j!|g~!|gG!%VF$!|gRL!|gv<E!|g3h!|g,g!|gZfQ<8Q>hO3S>kQ>k!|gn!|jB=!|jD=!#F{C=!#F{,S>!,cQ$Q<P!sP9R!}4%mO2S>n!}4~!}4CU!}4Se!}4ro!}4'P!}4:P!}4-p!}4~!}4H[!}4Vf!}4w_!}43n!}4,m!}4ZlQ<RQ>nO3S>qQ>q!}4q!}7B>!}7D>!}7D>!#Q4C>!#Q4,S>r!}Y&j!sP9S!}Y%sO2S>t!}Y~!}YCo!}YR=!z,qS>u!}Y'j!}Y:j!}Y-v!}Y~!}YHu!}YU=1!}Ywy!}Y3t!}Y,s!}YZrQ<lQ>tO3S>wQ>w!}Yt!}\B?!}\D?!}\D?!}\D?!#[jC?!#[j,S>x!}~%=5!sP9!#Z%%yO2S>z!}~~!}~B=:!}~SJ!}~r{!}~&=5!}~9=5!}~-|!}~~!}~G!$~s$!}~RK!}~v=D!}~3z!}~,y!}~ZxQ=7Q>zO3S>}Q>}!}~w!~%B@!~%D@!~%D@!~%D@!~%D@!#fmC@!#fm,S>~!~K%8r!sP9U!~K$?0O2S?1!~K~!~KB99!~KS\!~Kq?2!~K&8r!~K98r!~K,?3!~K~!~KHR!~KV]!~KwV!~K2?1!~K+?0!~KZ~Q=PQ?1O3S?4Q?4!~K&g03UmS?5!$+NFC!,j&F4C!$+KmE!$+K]fHQ?5!uD>B!#te9IQ!0Od'!uU7!/-I/!$3''IQ2>O2S?6!0M>,!sG3@O2S?7Q2D!sA5!0LU&!s>3!0LD4!sH3JO2S?8Q>?!sA5OO2S?9Q2R!sA5!0J~+!wA31GfK!$5G,!/0;V!#8P4!#8SAA!t_$S?:O2S?;O2S?<O3S?=!#8_8A!#kT&?!w8$?O3S?@!#8h8A!#b>&?AO2S?BO3S?C!#8q8A!#X[&?DO2S?EO3S?F!#8z8A!#NS&?GO2S?HO3S?I!#9'8A!#C~&?!wn$KO3S?L!#x{8A!#9+'MO2S?NO3S?OQ9H!zw5A!zw:HQ23Q?O!zx-!#3%N?OQ?O!~s&S?P!{Y%Q?O!t@$O2S?Q!s9$7!t0$!-K|$S?R!yo0H!{k&S!0V'-?T!sJ3!{n$U!{n$S?V!sD3FO2S?W!0UK$?X!sD3HO2S?Y!+622?Z!sN3!w5$[!{}$S?\!sD3!|$$]!|$$S?^!sD3!zJ$_!0T-&?`!|16J!|1-!/rl5S?aQ2`Q!0QN&Q?!uC$bO2S?cO2S?dO2S?eO2S?fO2S?gO2S?hO2S?iO2S?jO2S?kO2S?lO2f8Q9HQ?PQ?lf0!s1$QQ?kQ9H!,w?$Q?O!&}@%?;O5Q1Y!s=-k!s=$>O5S?m!s@0!&BS$?AO5S?n!s@1!zU$?DO5S?o!s@1j!s@$GO5S?p!s@0!%L5$?JO5S?q!s=,!%3?$?MO5S?rO2S?sO2S?tO2S?uO2S?vO2g03VGS?w!sX$L!u>+Q8rQ?NQ!s>&I!s>,=5Q?K!s>'F!s>,<jQ?H!s>'C!s>-PQ?E!s>'@!s>-6Q?B!s>'=!s>,;kQ??g03W[S?x!#4_&A!sF,!#tn~!#tn8GQ5v!$%tN1!s+$;cQ;c!zP$!#?{k!uqY;NQ;O!'Tp/2JO3S?y!tZ_S?z!t][QQ;R!'Rd/!t]%!%Qr`3]Q;!%s&$eS?|O8Q?zQ?!%;vYQ;tQ;uQ!v?c}!#H82>!'\<$!#H#_;wQ;xQ!vKfz!vK'~!#F\&?O2S@0!#F_&>O2S@1O6S@2!u>0!+[i$;WQ;kO2S@3!uO&;A!#?a'!#JRx!+a[V!$1+$!$'5,!$$5D!~E+!~GG!v&&dQ<1!%dR%2Q;c!v#%!~Tm54Q!w,%;z!w,&eQ@0Q@1O6O=!{N`<?Q<@!{Nc@4!{N4j!{Ne<BQ<C!{Nf<E!{N&@5!{N'BO2S@6!{N'AO2S@7O6S@8!{N9<6O2S@9!uO&!{N~!{Nc!$%t,!#~tD!{NZK!{N&L!{Nz9!wz&!{N+6Q@7!{NeYQ<Z!{Nd:!{N4p!{Nf\Q<]!{Ng_!{N';!{N'EO2S@<!{N'DO2S@=O6S@>!{N:PO2S@?!uO&!{N~!{NdU!{NI[!{N^e!{N&f!{Nz?!wz&!{N+<Q@=!{NesQ<t!{Nd@!{N4v!{NfvQ<w!{Ngy!{N'A!{N'HO2S@B!{N'GO2S@CO6S@D!{N:jO2S@E!uO&!{N~!{Ndo!{NIu!{N]=0!%eu%1!{NzE!wz&!{N+BQ@C!{Nd=>Q=?!{NdF!{N4|!{Ne=AQ=B!{Nf=D!{N'G!{N'KO2S@H!{N'JO2S@IO6S@J!{N9=5O2S@K!uO&!{N~!{Nc!#{S,!#xSD!{NZJ!{N&K!{NzK!wz&!{N+HQ@I!{Nd:xQ:z!{NdL!{N3?3!{NfSQ=T!{NgV!{N'M!{N'NO2S@N!{N'MO2S@OO6S@P!{N98rO2S@Q!uO&!{N~!{Nc!,3OI!#uV$!{NZ\!{N&]!{NzQ!wz&!{N+NQ@O!{N$9HQ?mQ?vQ!#b$+!#d%%!#b$3!s>'!#b$2!s>'!#b$2!s>+!#b$1!s>+!#b$$xQ?=!'9,&!s>$!xmw!xVApQ5v!$Z}N!#a`$<1Q<1!#a`p?}Q?~O8!s-%Q@4Q!#R<8z!#R<%RQ!#R<%k!|L~!|L\v!#R<Tp!|LT<2!#R<-<1!|Lw!w,$<E!w,&!#R</!wn%:Q!#N\8z!#N\%SQ!#N\%!wn~!wnc!#N\O!wnY!#N\+!wny!w,$<_!wn,!#N\+!wn%@Q!#J|8z!#J|%TQ!#J|%!wn~!wnc!#J|O!wnX!#J|,!wny!w,$<y!wn,!#J|+!wn%FQ!#GD8z!#GD%UQ!#GD%!wn~!wnb!#GDP!wnY!#GD+!wny!w,$=D!wn,!#GD+!wn%LQ!#Cd8z!#Cd%VQ!#Cd%!wn~!wnb!#CdP!wnY!#Cd+!wny!w,$=V!wn,!#Cd/nQ?u!#Cd+!$$M&!#Cd2!s>+!#Cd1!s>+!#Cd1!s>,!#Cd$xQ?@!';/&!s>$!#CL~!#CL7<;Q5v!$mbN!#CL%KQ<K!#CLp@4Q@5O8!s-%!#>\;<E!#>\%WQ!#>\$<6!|4~!|4[!#Bw$!#>\O!wI+!|4NL!#>\/K!|4w!w,$<_!w,&!#>\-!wn&!#>\9<E!#>\%X!wn$v!wn~!wne!#>\N!wnY!#>\-!wnx!':k$y!wn,!#>\'!wn&!#>\9<E!#>\%Y!wn$|!wn~!wnd!#>\O!wnZ!#>\,!wnx!&WS$D!wn,!#>\'!wn&!#>\9<E!#>\%ZQ!#>\$!wn~!wnc!#>\O!wnZ!#>\,!wnx!w,$=V!wn,!#>\/oQ?t!#>\,!$?i%!#>\3!s>'!#>\2!s>'!#>\%xQ?C!'8%&!s>$!#>D~!#>D8UQ5v!$zrN!#>D%eQ<e!#>Dq:Q@;O8!s-%!#9T<_!#9T%[!#9T&P!{t~!{t\[!#9TTU!{tUf!#9T/e!{tw[!#9T&P!#9T3!wn%!#9T:_!#9T%\!#9T&!wn~!wnb!#9TP!wnY!#9T,!wnx\!#9T&P!#9T3!wn%!#9T:_!#9T%]!#9T&!wn~!wnb!#9TP!wnY!#9T,!wnx]!#9T&P!#9T6pQ?s!#9T,!$Q}%!#9T3!s>'!#9T%xQ?F!'/s&!s>$!#9<~!#9<8oQ5v!%&UN!#9<$=0Q=0!#9<q@Q@AO8!s-%!#4L<y!#4L%^!#4L&j!{\~!{\\u!#4LTo!{\T=1!#4L-=0!{\w^!#4L&j!#4L3!wn%!#4L:y!#4L%_!#4L&!wn~!wnb!#4LP!wnY!#4L+!wny_!#4L&j!#4L6qQ?r!#4L+!$_1&!#4L&xQ?I!&z]&!s>$!#44~!#447=:Q5v!%+cN!#44%JQ=J!#44qFQ@GO8!s-%!{D<=D!{D&`!{D&=5!{D~!{D[!#3_$!{DP!wI+!{DNK!{D0J!{Dw`!{D&!w,%!{D/?xQ?L!&lG&EQ?M!z{~!z{:99Q5v!%%;N!z{&\Q=\!z{rLQ@M!&j'$!s$'Q?!+s#$?RQ?jg03Y=S@aQ?L!$pk$!~`&@aQ?I!s8&!#@$$@aQ?F!s8&!#RP$@aQ?C!s8'PQ?E!s8$@!s8'6Q?B!s8$=!s8&;kQ??Q@a!$sI&!s;%AQ?<f!%'$01=Q1YQ!+aT13Vf1O1O2O2O2Q2!+IT-!%rG$OQ1=Q!+am$df1Q!+W;2!$6h&<O2S@b!$6h&;O2S@cO6Q?z!tP03]Q>]!$9$-?|Q@bQ@cO6S@dO9!t}7!+F70!t}1!27m%!$z,AD!%3Z'S@ef1O4!28;%!ub:{g03ZRS@f!sq6C!sq-g!tB+f1!v='<3O2!/jT%!v?'!$_F%Q?}Q@2!uY8!+-F1!uY;!u\0@eO3S@h!$|@8D!%5y'S@i!ugD<FQ!ub;!sl+j!tK1gO3S@kQ;mf1Q@fQ!v%9MO2O5!v'3!$-e$!$3M$!v'9!'o#0!v'>Q!uu%@iO3S@l!$~o8D!%8Y'S@m!v$E`!v$;!sl,n!tH$k!tH$jO3S@oQ<8!u}&jQ!v3Dg!v3%!v53!#mN$!#r6$!v59!'Wj0!v5@!v&$@mO3S@p!%%S8D!%;F'S@q!v5Ez!v5<!sl+r!tH$o!tH$nO3S@sQ<R!v#&nQ!vCQ=2!vC'!vE3!#YO$!#^7$!vE8!'@e1!vE@!v:$@qO3S@t!%+G8D!%>C'S@u!vED=E!vE<!sl+v!tH$s!tH$rO3S@wQ<l!v%&rQ!vS`L!vS,!vU3!#Jh$!#OP$!vU9!'-%0!vU@!vJ$@u!%AM:D!%AM'!vOEW!vO<!si&!t?$w!t?$v!t?$!uw&vQ!vWn^!vW/!vY3!#A5$!#Eu$O9Q9HQ?TQ?ig03[`S@xQ1=Q?S!&8X/A!&8X-@yg03\>S@zQ=p!#6N&1!%/u'fDQ2>O!-sN$=!%03+2S@{O6Q?TQ!0Bn+1S!0Bm2!%0`&!ty$>Q@{Q?6f0O6i2X1!#@N$X!t~$VQ?hQ!ty&U!ty&@yQ!ta&@!ta&2DfDQ2@!t[+2DO2S@|O6Q?V!tU&2D!tO/2D!tI,|Q?7f0O6!tD-XQ?g!u5'!%4~%!%:t$!u9-O!sh'p+04?Q?Wf@Q2!&cB$WQ2XQ2FQ2\!xx%O6!s|$ZQ?f!s|3H!s|2!%2i/!t-,>Q?Yf@Q2H!t--H!t-3\Q?e!vJ'[!vJ4J!vJ&>?fDQ2J!vJ+>?O2S@}O6Q?\!tl&>?!tb/>?!vJ,}Q?8!vJ2^Q?d!tD']!tD4O!yK+Q=kO1S@~fDQ2O!tL+@~!u5$!t:$Q?]Q@~!&:K'@~!wx0R!tT+!&;z,@~Q2!/Yl'!,aC$1!s%~!s%q3g!-@R0!s$~!s$1!&?A0@~!&?A'2RO!&?A/?9!x[2`Q?c!we&?:!we-!%9V%!zo,<Q?_f@Q2T!zo-T!zo3aQ?b!%:'$fBf1g03]Hf1Q2\Q2\Q4mf0O5O2i2Y2Hr!t#$Y!s+$0g03^YSA0!%:0,L!#Kh%!s;0I!#Kk%!s;0F!#Kn%!s;0C!#Kq%!s;0@!#Kt%!s;0=!#Kw%!s;-!#7<&AQ?<g03_m!s@+O2Q?zQ@dg03a?SA1!0Q6$Q2d!#L%$Q@bO1Q!&73%C!&6~8>]Q5d!#V0~!#Qj@!&6m%{!#QjK!$Yu$5}!#U2p!$]w$5dO2e!#N0&O7O9!#K\$Q!vw0k!vw$0O1Q!&1S$2C!&1S8>d!vw~!vwFv!vwU<2!vwxz!vw'!%/q%7O9!$Xw%!vw/<6!vw$6O1Q!&'c$2C!&'c8>j!vw~!vwE!&'R%!vwQL!vww<E!vw'!$X+%!vw$:Q@>!vw1P!vw$<O1Q!%}N$2C!%}N8>p!vw~!vwF[!vwVf!vwx_!vw'!$?W%!vw$@Q@D!vw1j!vw$BO1Q!%vl$2C!%vl8>v!vw~!vwFu!vwU=1!vwxy!vw'!$+2%!vw$FQ@J!vw0=5!vw$HO1Q!%oe$2C!%oe8>|!vw~!vwE!%oT%!vwQK!vww=D!vw'!#um%!vw$LQ@P!vw08r!vw$NO1Q!%h9$2C!%h98?3!vw~!vwFR!vwV]!vwxV!vw'!#lX%7O9!'R@8!s$%i2Z4HDT!'^,$Zi2[3HDT!s3$[!s9%!s2Ai2\3Hms!s3$\!s+$Wi2]4__rc!s4$]!ui$\i2^4Hinv!s4$^!,Gz$n211100001012!s/$0!&es$Wi2_3Hf!#F`$_!sSE`2H!3'p$`!sRC!s+$!19F%n20!sL-123000i2a1e!u-$ai2b4Hsok!s4$bi2c3Hfb!s3$ci2d3Hv!s3%di2e5Hpin!uy%ei2f4Hsc!x5%fi2g4Hsc!v{%gi2h2C!045$h!0Sr+p!0SN$i2i3A0!yD%ii2j3A0!sk%ji2k3P2'!s3$ki2l2CM!s2$l!sp%i2m2C!t0%m!s+%i2n3C5!sq%ni2o3C7!/'6$oi2p3C6!#L9$pi2q3U2!s@%qi2r3U2!t@%ri2s3U2!sz%si2t3U1!zP%ti2u3U1!u:%ui2v2U!s?%vi2w2U!s>%wi2x2U!sq%xi2y4HIM!/+R$yi2z2UO!s2$zi2{4UPB!sN%{i2|4UST!sh%|i2}3US!s3%}i2~3FR!/,0$~i303PzfpB2130i313Pza!s3$1i323Pi!}'$32i335Pstr!v0$33i342PS!s2$4i353MO!s?%5i361!{T$36i373MZ!s>%7!s9'83_H9pB0138i393HG!z#$39i3:3_H!~-$3:!yf7!z`03;3_H7!sS$;!sSE<3_H6!sS$<!sSE=3_H5!sS$=!sSC!sF+0!ss;>3_H4!ss$>!sSE?3_H3!sS$?!sSE@3_H2!sS$@!sSEA3_H1!sS$A!uwEB3_H!s3$3B!sSEC2_H!sR$C!sR?2!sR$D3Hf!|q$3Di3E3HIN!s`$Ei3F4HOUT!s4$F!uDEG5H!zG%013G!tqEH3HPB!sS$H!sSEI3HHD!sS$I!sSEJ3HPV!sS$J!sSEK2HW!sR$K!sREL2HS!sR$L!sREM3Hsp!sS$M!sS=i3N2RF!wB$Ni3O2Ch!s2$Oi3P2Cp!s2$Pi3Q2Cw!s2$Qi3R3Hol!s}$Ri3S3Hao!s3$S!weET4Eout!sT$T!sTEU3Ein!sS$U!ubEV2Lh!sR$V!sREW2L!v5%W!sREX2Lw!sR$X!{+EY2HC!sR$Y!s+$?i3Z2MF!s2$Z!t8C!sL$@!sLH!}_F[3HR!tY%[!sSC!wNC!sl$B!sLHC!xBE\2Zs!sR$\!sxHO!v/HP!sLHQ!x/C!v{%i3]2MP!s2$]!w/E^2M!}E%^!tRH!#65E_3Hpb!sS$_!syHC!syE`3Har!sS$`!sSEa3Hsc!sS$a!sS'1!{X<b4El!08O$3bi3c3Eh!s3%c!xxEd3Ew!sS%d!sS=i3e3HS!#;@$ei3f3HRZ!s3$f!t/Eg2H!#8&$g!u>+0!u>;h3HDIpB213hi3i2P!#;X$ii3j2P!#<9$ji3k3P1!s?%ki3l3P1!t9$3li3m1E!s1$mi3n4reg!uN%no").
Qed.

Ltac open_min :=
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let Pstrm := fresh "Pstrm" in pose proof (dpu_strm _ _ _ HP) as Pstrm.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma le_bytes4_m1 : Z_to_le_bytes 4 18446744073709551615 = Z_to_le_bytes 4 (-1).
Proof. apply Z_to_le_bytes_mod_eq. reflexivity. Qed.

Lemma x64_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0xf1c)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0xf28)) : word) M s6u_rom)
    /\ DI m1 M (set_last_flush X (-1))
    /\ getr R 2 = zw SP /\ getr R 12 = zw 0
    /\ (forall r : reg, reg_in r [10; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG. open_di HDI. open_hregs HRG.
  run 10%nat NoDirs NoReads NoBounds (@nil Z).
  rewrite ?le_bytes4_m1 in Hms.
  di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KLastFlush].
  ex2. split; [exact Hms|]. split; [the_DI|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

Lemma x38_blk : forall regs m,
  getr regs 2 = zw SP ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0xff4)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0xf28)) : word) m s6u_rom)
    /\ getr R 2 = zw SP /\ getr R 12 = zw 0
    /\ (forall r : reg, reg_in r [12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m P2. open_min.
  run_gen [(2, EVar 33%nat)] 6%nat NoDirs NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

Lemma xf0c_blk : forall regs m,
  getr regs 2 = zw SP ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x11c8)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0xf28)) : word) m s6u_rom)
    /\ getr R 2 = zw SP /\ getr R 12 = zw 1
    /\ (forall r : reg, reg_in r [12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m P2. open_min.
  run_gen [(2, EVar 33%nat)] 6%nat NoDirs NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma reg_in_true_In : forall (r : reg) l, reg_in r l = true -> In r l.
Proof.
  intros r l. induction l as [|x l IH]; cbn [reg_in]; [discriminate|].
  intros H. apply Bool.orb_true_iff in H as [H|H].
  - left. symmetry. apply bv_eq. unfold bv_eqb in H. apply Z.eqb_eq in H. exact H.
  - right. apply IH. exact H.
Qed.

Lemma epi_blk : forall regs (regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> FRM m regs0 -> getr regs0 1 = ra -> getr regs 2 = zw SP ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0xf28)) : word) m s6u_rom) (mkst R ra m s6u_rom)
    /\ getr R 2 = zw sp /\ getr R 10 = getr regs 12
    /\ (forall r : reg, reg_in r [1; 8; 9; 18; 19; 20; 21]%bv = true -> getr R r = getr regs0 r)
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 10; 18; 19; 20; 21]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs regs0 m1 m X HDI (C1 & C8 & C9 & C18 & C19 & C20 & C21) P1 P2. open_di HDI.
  pose proof (dsh_ret _ _ _ _ _ _ _ _ _ _ _ HH) as Hret. rewrite P1 in C1.
  pose proof (u64_range ra) as U1. pose proof (u64_range (getr regs0 8)) as U8. pose proof (u64_range (getr regs0 9)) as U9.
  pose proof (u64_range (getr regs0 18)) as U18. pose proof (u64_range (getr regs0 19)) as U19. pose proof (u64_range (getr regs0 20)) as U20.
  pose proof (u64_range (getr regs0 21)) as U21.
  pose proof (u64_range (getr regs 12)) as U12.
  run_gen [(2, EVar 33%nat)] 20%nat NoDirs
    [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
    [(36%nat, 2 ^ 64); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64); (42%nat, 2 ^ 64)]
    [bv_unsigned ra; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9); bv_unsigned (getr regs0 18); bv_unsigned (getr regs0 19);
     bv_unsigned (getr regs0 20); bv_unsigned (getr regs0 21)].
  exists R. split; [exact Hms|].
  split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|].
  split; [| fr_weak Hfr].
  intros r Hr. apply reg_in_true_In in Hr. cbn [In] in Hr.
  destruct Hr as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]; first [rewrite P1; reg1 HR Hfr | reg1 HR Hfr].
Qed.

End Walk.
End FXG.
