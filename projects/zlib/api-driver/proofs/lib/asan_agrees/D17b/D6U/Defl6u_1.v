                                                  
(*                SPEED edition (             ,           ) of this       text: proof-only (    ): each `etransitivity; [vm_compute; reflexivity|].` (a ROM cell read, 28-29 s) becomes `match goal with |- ?l = _ => let v := eval vm_compute in l in transitivity v; [vm_compute; reflexivity|] end.`, the same middle term (the vm normal form of the left side) computed first, so vm_compute never runs on a goal holding an evar (                    ); and the four 44-step runs (pro_a's three statuses, pro_a57) over a text-local symex_open (E1/SymEx2Tac.symex word for word, its five side-condition asserts left open, each closed in its own sentence by symex's own tactic and run_gen's tail; run_open_gen = this text's run_gen over it;                     ); statements unchanged. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_6_free Defl6_M_free DeflSlow6_M_free.  (* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u CalleeKits6u TreesRod6u TreesApi6u TrApi6u
  FillWin6uA DeflBlkApi6u DeflKit6u FlushPend6u DeflSlow6u_8 DeflSlow6u_9 Defl6uApi.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_Defl6u_1 () := KReplay.lz_vm "#$wDC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00C<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3D6U8Defl6u_13FXG4Walk:dstat_liveC:!t#T8ZlibSpec6zmodel<DeflateState9ds_statusI!uq+4Init5Logic2eq00C8!tBUPropExec4getrK!vOD!wd>1Z!w]/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zw!sjY8DSLayout6p_strm!x,V!y-+9DeflKit6u7DI_init!std6uApi8DEFL_K6u!sui9!su$FR!svf!uc$2DI!zY83and00!w]Y7BitsLib2BR!ts_6Segs6u8s6u_segs!ugjFdC56Stdlib6ZArith6BinInt1Z3mul!~as>ds_lit_bufsize!u;jRZ!#4Yvwindow!t$s7ds_prev!s~whead!s~wstrmI!#63>0!wFx_!y9Z!t$@<ds_hash!t'$!#9~9x00!s@29Datatypes6option00I!#:HT6CatSim6msteps!#;3amkst!#3We7s6u_rom!#?+p3FRM!#6,YRomRead9rom_clear!#4O<sub!sC=pow!x3<4bool!#7wZ9!#=B$Tac6reg_inK!t5<list!#?83!sF31K!tuA2!tuY6MemRel9!s7$_out!v+=prod00K!sFA1!#;E`6BR_out!#@ia;dsl_scalars!sqb:dsl_arrays!#3je9TreeM!s0$tree_len!toc9dsl_pendA!xo`6mapped!t[b8dsl_SIZE!snb=p!uI$ing_bufC!#BK7notK!#6}B!{{a5cell!wfc8p!#>a%!t{<3na!~]?!sE$1!z;f6ZIface7arr_len!sxrget!#KWdprev!slehea!{/[Z!#3H&z!#3Hc!sq'9zsl_inpu!#<v_<DeflBlkApi6u:zsl_outA!#L@j6RZmisc!ssi3CST!ual5rod!u\k3GDo!{\m3arr!#EMr8cs!yA&!#@?;ad!#NJ<6of_natC!#5m;length!u+s:cs_out_!#Kvu<cs_avai!{U$!un<2le!#ZL?1!#9876eq_ind!yri<region_facts!tw>t!#3Ta6zp!#AW]!sl'5zp_in!upi9dsh_flush!svi8!#?p$_iC4!vd&9micromega;ZifyClasses;rew_iff!z5$!xN2Peano2lt!siB5mkrelI!#<h?0!x;34Znat5Nat2Z6inj_lt!#aB72eq01!sb>9is_nonneg!yD<>pow_po!sN'!#Q=7!#bQ$0!sj<:pow!sf9!u^,:comparison!sp>7!sL%eI!vr5:ZM!v},!s\$!xl$!#R~=!#LB$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#Q]A1!sxA=!sx0C!xo<4find!#;-;3fs!#;K,5Lists7ListDef3nth!#6<U3D6S@!#@#,_free3ZRF!tS=snd!#lx@;bv_unsigne!#9|d6uApi5dpu_S!sri8dpu!#m8h!su$6dpu!#9jf!ss,za!#Hhcp_zalloc!tdof!tdb8zp_zfree!#_Rp9frame_im!#9>82or!#evW!#I+86zrh_S8!#F#<modulo!t>l9zrh!zj$8!syl7zrh_PB1!swl5zrh_OC;!xCj7dfh_img!#gD^9u64_range!zrb:zsl!|Y'!#Yh^4cell!#Svf!|O%!sofstat!#t/_4DS6u9ds6!#6K%!#B=;add_0_r!t:d;!t:&atus!#3Iqmask_!wi$!#3I68!#Mf$_rC3!#;<$7tactics<f_equal_help!#=j59SatDivModCZ_mod!#F-%!s,&!#DR?2!#AcD2!#AcH!#BUE3!sIE4!#Lriapart_ij!{%Y:FillWinMem5!sp$!#A#j:zr_!#RG$sK!#B>96Forall02I!~gY!#pE$8sideco!$&-\!sn+c_deno!#S7Y!#q{+3mkE!#Cq<app!t/c6NoVa!#h<Z!sm,2F!#t^c3F0'K!x'i1K!$;X?5Instr;branch_!sX&!{XY!$50+4e!~T%!sni!t^k;!vpj3!sn`6!}s%!uL[!t\45!xNT2!sXT5!#U?E8!sJF7!#Fv75False!#3lZ!$<?-ed!#:H?3!tqF6!#:IH3!#BB_<cell_read_a!#e%<9mod_small!#_&A9and_morph!sOB6eq_if!#ws88!#`V$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#aTDapp!w}F5!#>VD7!#Hu^3rdn!#{1C1!$KC:?!s<26BvBase=bytes_le_to_Z!u\F3K!#avF2!#>VB1!#=f_9scs!#=gh=!t^%_of_rev!#fA73a!#:/m3!u#c7pins_okI!t^i!#5Hevv!uJc8vb_go!#A,e8f!soj7rg!so$I!#<Uf!#F:`7flat_ok!sk`6sok_ok!~{K>Riscv!sE+8store!tR\!vu,>symex_!su'!#<y2!#qf%e!#p|Ee!#7\A7!#ru%!#\j<to_na!#3Fc8!y?&!z0d;!v9&ound!#[dk4dfCu!#Ck_9sym!#XL$!$WqA3!|9asentry00K!slg1I!uij!}pa3run!y,d!uH$!t]%!$M+=N00!#m{@5bv_eq!#47`regs!#47d_reg!#7Fdchang!$?OZ!sn-sr_pi!$AtZ!uJ&5sr_id!v5ainv!vyc4s_pc!sh`9mem!#B5^!v-+_lo!#h`V7CatExec6wbytes!#FIRZ_to_le_!sc%!$-ThDI_st_top!uE^D!$6-$_!tn0!$+\9x!#G@[!#O=$@cell_write_other!#nwkB!t$-same_!#<'Z!$S{&@!$S{'_!x^&!w%VStoreOk<!sh%_grows!#he;tra!~Ib6s!$Ey]!#3}+:!$Tz$_sub!x\a!s7$_out!va'!st_>!st,refl!thasub_franges_here!w[,7!#C%%?Relation!$70+flexivity!sTEBPreOrder_R!s]&e!#Cr;;le_preorder".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2.run segs C fuel true dirs rds ss0 []) in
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
  ltac2:(KReplay.run1z (kr_t_Defl6u_1 ()) [] "#8&cp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>g003Lg004eS1?p,2dsO1O1g006?S1@Q1=g006YS1Af1g007ZS1BQ!tN$8=S1C!t<$!ta$DO1S1Eg008[S1Fg0097S1GQ15Q1EO2dO3O2g009ZS1Hg00:^S1Ip,1p!tw%JO3Q!t;$Q1Af2Q!t1$Q1CQ11!t+&KO1S1LQ1FQ!sz&L!sz&Q1Hp,5flushO1!sl/3!sl-!v0,M!si-M!si$S1N!sl&2sp!si14!si-3O1!sa-!s7%!sf&OO2p,2raO3g00;dp,3ROMp,3memp,1Sp,1pp,2zp!v{$!t{'!sX$!tB$g00=2S1Pg00>AS1Qp,2HHO<g00?QS1R!suC2spQ1PQ1Q!sI'!s+%2dsO<S1Sf0Q1Sg00@ZS1Tg00A5g00B6S1U!v8'!s%+1!y`71!s/11!vh+VO1S1WO1!s$'S1X!s,%YO1S1Z!s?,!s<%[!t=71Q!sO5\!tf:1Q1Y!sR1O1S1]g00CB!v6=O6S1^!v[1g00DKS1_g00DhS1`!{Z&!tE$!|?$aO2S1b!vg/;S1cQ!v]$FG!wVXg00GPS1d!t:&g00HjS1e!s5,JBS1f!s5,KZS1g!}C'?S1hQ1TQ1@g00M2S1ig00MPS1j!u1+!s0'O3S1k!sR%Q!sM$NjS1l!sM+l!sM-m!sJ%Q!uw-`!sE-nO2S1oO2S1pO2S1qg00PGS1rQ1>!s%$r!~x%PaS1sQ!#46%8!wZ%tO1S1upB1000S1vQ1v!vZ%QCS1wQ1Ug00RFS1xp,2fxf:!|s$<!xd-1!y5-1!s5@!zI&yO1S1z!y',{!y>3!s=%|Q1FO3S1}!wZ+SGS1~O5Q!tZ'1!tZ4!tH8!t-920!t-%21f0Q1~O5S22O3!wS$!}{Mf0f0!}s'23!vV%TRS24f0f:O2!s7%UdS25f0!|74!s%5;!tj'6!t{37O1S28!|z=!s+%XO!u`89O3S2:!y~'=Q1A!vY&!#5q$8O1S2;!v+&<!#6\%1S!yo$2=!s]9M!sU&>!sU$g00VlS2?!v8&C!u@$S2@O2S2AO1S2BO3S2C!sq9E!sq&DO2Q1JO3S2E!sO9L!sO&F!#9=3S2G!uT<WO1!s^&HO2S2IQ1HQ!#<$,O3S2J!sc<2Q1VO1S2KO1S2!tN'M!tN$Q2?g00WIS2NQ1MQ!uc%OQ1MO2O1S2PO3S2Q!t#<3!td+R!#:,'S2S!sV$6Q15O1S2!#3I%WfS2Ug00XFS2Vf0g00YMS2WQ2TQ2>Q!s/&<!s/'M!s/'H!s/&!tB,z!tB&!s?41Q!}J$2X!sG&g00YmS2YQ2TO1O3!s$,S2ZO2g00ZMS2[O3S2\!#=W,f1O2S2]Q1Af<f1O2O3!#3Z$i201rpB1120g00ZmS2^Q2Wg00\4S2_Q1iQ1iO2S2`g00\TS2a!s9%Q2AQ2@O4Q2YQ2`O1S2bO3S2c!}L%f0O3S2dO2!s$9i211MpB0121O2i221R!s3$2O2f0Q1cQ1q!w0$hQ1pQ!#5{/!#5U%Q1wQ1U!#3o'>Q!#44&Q1~O5Q!#30&!~Q$Q!~L$!{o$TQ!|u%!|D%!{W%!{4%!z_%!z$%!y,%!x[%2TQ!vc+!vZ%@!vZ/!vU%Q!u_=!uZ'!uU/!uL%TQ1kQ1o!uUGB!uUEB!uUkD!uUd!uL%TQ1mQ1n!uUGF!uUEF!uUkH!uUdmQ1ng00]4!u9$[Q1\Q1]Q!#AL2Q!#A$/f=O<!#9b$^9!s]/!#:`3dsO8S2e!sR%_DQ1U!sI/2dsO4S2f!sE%`NS2!#@c&!s8%ae!sW/p!sW+h!v&$^!ts-3memO3S2i!s_%bnS2j!t8,g00d2O3S2k!s_$j!#=w'e:S2l!#K,$Q1!~M$m!#@F$fGS2n!w/$u!~^+1g00f`S2oQ1tO1S2pO3O1Q!sM21O1Q!s@%S2q!#4>&31x!wa$3S2rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2x!y,&eQ2x!z$GK!z$EK!z$kM!z$c!uL&TQ2fQ2w!uUGO!uUEO!uUkQ!uUd!uL%TQ!{',2v!u\GS!u\ES!u\kU!u\d!uS0TQ2hQ2u!u\GW!u\EW!u\kY!u\d!uL%TQ2iQ2t!uUG[!uUE[!uUk]!uUd!uL%TQ2kQ2s!uUG_!uUE_!uUka!uUd!uL%TQ2mQ2r!uUGc!uUEc!uUke!uUdmQ2rfVQ1h!#;3$gBS2y!#;o'g00hES2z!#:t&!#Ir$g00iMS2{g00ilS2|!s8$jKS2}Q1iQ!#Vw'O2S2~g00k]S30!s@331O7S3!u|%!t>0loS33!t>'MQ2{!s%$|O1O1S34Q!t2&e!sp-5Q!t,&!s;/6O7S37!t,5n5S38!t,,!sx,f!sc-9!sx'!s;/:O7S3;!vD%o;!sz+Q!#b9&!#Si%1SQ!#YD+6S3!#@i$10F!#?d,2zp!sK-4S3=!sK%1O!sH93S3>!sH%2c!#[YW!sr-<S3?g014!#UP$!wZ,!v],!um,!s]-5S3@O2S3AO2S3BO2S3CO2S3DO2S3EO2S3F!|%Gh!|%Eh!|%kj!|%c32Q3FQ1TQ37Q3E!uUGl!uUEl!uUkn!uUd!uL%TQ3;Q3D!uUGp!uUEp!uUkr!uUd!uL%TQ3<Q3C!uUGt!uUEt!uUkv!uUd!uL%TQ3=Q3B!uUGx!uUEx!uUkz!uUd!uL%TQ3>Q3A!uUG|!uUE|!uUk~!uUd!uL%TQ3?Q3@!uUFp+01A!uXD!sL$!u[jp+01C!u^d?!#:U$5:S3G!u2%O1Q1T!#:c-!s7$Q2^g016I!#:p?!#:,,8!#:|-O3S3H!sk$!#T;%Q!#fK'PO2Q1PO3S3IQ2rO2S3JO2S3KO2S3L!wAME!wAHE!wAnG!wA`!s]%f0Q!w<-3L!w?53K!uzMI!uzHI!uznK!uzh!ui51TQ3HQ3J!urMM!urHM!urnO!xnj!u^$1TQ!{f$!ugMQ!ugHQ!ugnS!ugj!u^&f0!uc$!#z;%Q2~Q1_Q1M!#z\,2S3MO3S3N!sL,35!#z|/3O!sA-9!#zp/3P!sA%g017Sg018a!#4K,1S3QQ3QO3S3R!sh+g01::S3Sg01:WS3Tg01;7S3U!sA%;W!sf/O2S3VO1S3Wg01=2!t%1XO2S3YQ3YO3S3Z!#6^$>OS3[g01>kS3\Q!sI%]Q3[Q3WQ3WO2S3^O2S3_O2S3`O2S3aO2S3bO2S3c!y$JV!y$HV!y$nX!#9tcNQ3cQ1TQ3OQ3b!u^JZ!u^HZ!u^n\!u^d!uU%TQ3PQ3a!u^J^!u^H^!u^n`!u^d!uU%TQ3RQ3`!u^Jb!u^Hb!u^nd!u^d!uU%TQ3ZQ3_!u^Jf!u^Hf!u^nh!u^d!uU%TQ3]Q3^!u^Jj!u^Hj!u^nl!u^d]Q3^g01?IS3d!#:+&i!#]/-Q!#_I2!#^3&f0Q31O7i241z!sx$4frQ3MfEO6!sfHQ3M!sg$Q!tG%35!tG3!#_R-34f0Q36O7!t8&o!#;T+fB!t?2!s^1!sO,!sf$!t<'9!t<48!t<3:!t<+l!#<O+f?!t<3!#`A0!$8t+3:O7g01?e!$@WR!#^b&2HHO<!z#$TQ3[Q1P!$B9$2Q3[!sN%!$/G$!$,?%1Q2!$>w$3eO1S3fO2S3gO2S3hO2S3i!sn,3\p,1SO2S3j!s5$S!#aO$!$4o@K!$4o73kO2Q!t4%lO2S3m!t4%g01A8S3nQ3\!xl+!u,$Q3S!x},3M!sc&O2S3o!tn/!x0+!s[+!xA+!s[0p!s[18!s[3!w`+!#B=$!#AZ'2!sj-q!sj0!#{k&!t|,!#{|,!s[,r!s[0!$HO'2S3s!s^&!s:'!vv1z!vT%tO1S3uO1S3vO2S3w!va&xO2S3y!t%/g01ATS3z!yD$!uP/!s8'Q3YO2S3{!th+|!sb/BZS3}!sb+S3~Q3n!se$!s;'!#h/%3Q!v1/40O2S41O2S4!s5$3O2S44O2S45O2S46O2S47!#4r$3iQ47!#5sH22!#5sF22!#5sl24!#5sc!uU%TQ3mQ46!u^J6!u^H6!u^n8!u^d!uU%TQ3oQ45!u^J:!u^H:!u^n<!u^d!uU%TQ3pQ44!u^J>!u^H>!u^n!$9_c!uU&TQ3qQ43!u^JB!u^HB!u^n!$9hc!uU&TQ3rQ42!u^JF!u^HF!u^n!$9qc!uU&TQ3yQ41!u^JJ!u^HJ!u^nL!u^d!uU%TQ3|Q40!u^JN!u^HN!u^nP!u^d|Q40g01C_!#DIc!#CV%!$N0%2S48Q3[!s6'Q1C!$a,$49O2S4:O2!~G&h!sa$!#y:$!w'HT!w'HT!w'nV!w'd!#{iRp+02X!u^HX!u^nZ!u^d!#{rRp+02\!u^H\!u^n^!u^d!#{{Rp+02`!u^H`!u^nb!u^d!#|+Rp+02d!u^Hd!u^nf!u^d!#|5Rp+02h!u^Hh!u^n!$0yd!#|>U2l!u^Hl!u^n!$1&d?!u[$!#w{/!ufK30!ufG30!ufm32!uf`!s]%f!#zcn34!uzH4!uzn6!uzh!#zce38!urH8!urn:!xnj!#zcX3<!ugH<!ugn>!ugj!u^&g01DoS4;!#F@]!$G#&!s%$34O1S4<O1S4=O1S4>O1S4?g01F>S4@g01FiS4AQ4?!sV&4?O1S4BO1S4CO2Q3nQ1C!$m&$4DQ2;O2S4Eg01GAS4Fg01GfS4GQ1iQ4AQ3TQ3ng01HES4HQ4?Q4Dg01HgS4I!sH$DO2S4JQ4CQ2;Q!s:%!sw%KO<g01IAQ3!t6$L!#bW&WO2S4Mg01IfS4NQ1MQ3fO2S4OQ!#d2$1MO2S4P!sU'f!t~%3\Q3g!vx'S4Q!s/'R!#b5&!s\$Sg01JNS4Tg01JjS4U!t,%f1O3pB0000i252Ha!wn$5S4VQ4SQ4!#dA'!t-+!x_$5S4Wf1Q4Ig01KNS4Xg01L4!t:'O2Q4PeS4YO1S4ZQ4QQ2Yg01LUS4[O1g01MAS4\Q!s3'aS4]Q1i!s3$N?S4^!s3+]S4_g01OAS4`!s;'OlS4ag01PKS4bQ4bg01PkS4cg01QKS4d!$#Q$R6S4e!wJ,fg01RYS4gQ!s<%!wL%hO4g01S@S4iO7g01S`Q!t6&Q4cO2S4jg01TBf0f2Q4IQ2Ug01U4S4kO2S4lQ1@!s9&Tf0f!uk$kO3dg01V!$&'$\f1O3O4S4mi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q4Ef0i297__arith!s<$9i2:7__sat13!s7$:i2;!s7&2!s7$;!s='<4cstr!s4$<O4O>!$eV,1V_S4nQ1i!vE%W<S4oQ2`Q!|/$WXQ1P!$gN%sp!}61O6S4pQ!$qp'3\Q3\O4S4qO4S4rO3g01XdS4s!sF&4rO3O3Q1=Q!#Pi$!#i<&g01YAS4tQ1<f0O2S4u!{%%4uQ3wO2O2S4vf4f1f2f1!sG%wO2i2=2Hx!zW$=!s+$!t#$4vQ2q!zL$=!s+$3Q!#3J`4BQ4@Q4A!s/$!~h-yO1S4x!yI&yQ4FQ!~^1Q4!sb%x!~@&4xO2!~Q'KO<Q4LQ4MQ4OQ4RQ4VQ4WQ!{z'!{h$Q!{p&Q!{k&Q!{f&Q4_!zL,aQ!{R$Q4cQ!{H$!{,&!t9%gQ4hO4Q4iO7Q4jQ4m!y}%!yq%!yh'yf0!y]%!y;%!yG/!y?6Q!y:'Q!y5&BQ4pQ!x[%zO3Q!xV,z!xV1!#mf+!xH/{!xH%{f6f1Q4w!#8[%!x:/{!x:2g01Yk!x03HPO4!#5F$!#s~$g01[7!sK=!#p],g01\F!sP9~g01]S!sB81!xM$3\g01^`S4|!#og+4}!uQ$!s8'Q2OO2S4~!t7$_i!ssCa6S50!ss,51Q3nQ!s8+!ss%52!ss$b>g01cVS53!#sM&!%&`,!#vd19!#vP/54O2S55Q54O2Q28!#rP$1!%,vC!s%$3u!#wK6!t#'6Q55O!tm%d0Q1P!|}/!#3>3p,2HLO8Q1!$8,%e@S5!wz$!|_%58Q3\O3g01e`!sqPQ57!#uq+!sq%9!sq'g3!sqK!#yP%l!y>-hD!scQ!#vR,g01iS!#41Rp,2HFO:S5:Q25!}4&28Q29!uA$jdS5;!#BV%LQ1!y0$<!$J'$!#=/$4tQ1<Q5<O2S5=!}$%5=!yY$O2Q!sa+M!%+9%2;!%A%+2;!%BO%S5>!sx6>O2S5?!sx&?!sx4N!%,307O1S5@O1S5A!t0,5A!t0+B!t06BO2S5!#6g%5C!t04O!%0s/!t'%DO1S5E!t0-!%E_&S5F!t06FO2S5G!t0&G!t04P!u:0!t0%HO1S5I!t0-I!t0+J!t06JO2S5K!t0&K!t04Q!%3/0!u5$LO1S5!%F4,5M!t0+N!t06NO2S5O!t0&O!t04R!wN1!t0$PO1S5Q!t0-Q!t0+R!t06RO2S5S!t0&S!t04S!u:1K!~c%T!t,-T!t,+U!t,6UO2S5V!t,&V!t,&g01kj!$gEGp+02PO7g01m4S5W!$/U,!$%R,2@O2S5XQ4C!#7;+O5g01n6!t3LQO7Q!t-;!#66'5D!#5\&YO2S5ZQ4C!#7`+!t@$o?!t@LR!t@A3tO1S5[O2S5\Q4Cp,1SO5g020H!#3d3ds!#OK$5!sv2!tB$3\O2S5]Q4C!#;X+5!$4+%5]!s+$!s[,f0!sN1pB0124f0p,1Sg021SS5^!tX$1O6!s^/!t8$!s`0g0224!tx:>!tx9!#7n$_Q4=!%<n,5g023A!sO&5:O2!vR33\!#:v9!%Ch'!s8/8!#:q6`!s3/aO2S5b!uC$C!sh42!t7:!s28!s%M!t4I!%C{2!s$uS5cO5Q4IQ1=!~]&[Q2>O2S5dO2!#U_%!s>'1NO2Q5dO3g024YS5e!sC$!%S}&!s3$@Q1=f0Q1HQ3S!%=D%2S5fO1S5gO3i2>1b!yw$>g0257Q1i!si%!sl'Q5f!#G{%1=!#Q4$Q1HO2!#Gy$g025TS5h!yP-iQ!$9@%\!s7&!s4'58!#Qu,000S5k!#H`0!%C#+5lQ!#Sg'2@!#Sg'2O!#Sg'5m!s/'n!#S&%!#SR$2@!#SR+!#SL%5o!#SL/!sk,!#SL%5pQ5h!#@V2qQ3sQ!u1,9!u13rf2Q4YO1S5sQ5mf5!s3&tQ4QQ1i!#Jv2g026ES5uQ1if1O2S5v!#K$Gg026cS5w!wC$3O2S5xg027FS5yg027mS5z!sL%8PS5{Q1iQ5x!#Sc&!ve$|O3S5}Q!s-%~!#KfAi2?4__x1!vU$?!tB$@Q1if0!#Fq$f0!s{%6!s-'!w-$112?f0!z,&!#S&&@!#Rq$!t#&@i2A!s7&5!s7$Ai2B!s7&!#SL$Bi2C!s7&4!s7$C!sN'D!s=&!tw%D!sv'E!s=&8!s7$E!#MS%8!{|&\!|<$p+03XO6!|>0\!|>&g!|>$93S62!#^0_|!$F<'!#Ql$!s7,!zr+1!%]k&S63!#Qn82|Q3\!|q&3\O2S64!s}+!sd&!}7'!sr,5!#R3'5iQ!|W25lQ5nQ5oQ5pQ5qQ5rQ!zc$Q!z\%!#RQe!tt%6Q!#Zi'!tg-7!#RdB63!#Rd/@!xY%!xv%!xk/!x`/!xU04!w3'!vB&2{Q4CO1S68!#V-+3O1Q5AO2S69!w;:!w#265Q68Q5A!w0&!sb%:!w'~!w'>67!vx,!tW%;!vsD9!vscO@g02:BS6<!#Vm%2|g02;I!#\|?6=!#W6$6>!s['!vu&!s?&O2Q!|pd4?!|k,4?!|f+4DO2S6?!|a?64!#g5$Q4J!x7~!x7?!|1%f!x+D?!{yj4?Q!{l'4D!yR&@!#^l9!v8&!{]&!{R~!{R@4fQ4gQ!{GF@!{GeQ6<Q!zh+4?!zc-5!%n]$i!#Fp+!#RP&PO1O1S6AO3S6B!sN;1Q3t!sN%CO3S6D!ss:!$SF+1Q5L!#Cx/6EO3S6FO2S6G!#szI!$aeG3!$aem3!$ae`p+03^Q6BQ5e!|&$A!vA$!uaH!$/66S6H!ud5dO2S6I!ugE!uO&IQ1Hf2O1O3S6!uyI!$/N>S6K!u|FB0124!#O_%!y7-!#Of/Q5_Q4=f0!#O`&S6Lf7Q6Af0!#OV0!sN%Q6AO5g02<\S6Mg02==S6Ng02>ES6O!sR+g02?KS6P!y'$g02@OQ1iQ2WQ1i!#I3$WQ!%`[%!s9%!$>r%!s=%!#GC+!s5$!#eJ,!s6$!#de,Y!~G$!%bk/6Qg02@lS6RO3S6Sg02B3S6Tg02C6S6UO4S6VO3S6Wg02D:S6XQ2[g02EBS6Yg02F4S6Z!#yS/!s%e68O1S6[O1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fO1S6gO1S6hO1S6iO1S6jO1S6kO1S6lO1S6mO1S6nO1S6oO1S6pO1S6qO1S6rO1S6sO1S6tO1S6ug02G<S6vQ3\O1O4S6wQ2WQ6NQ6XQ4kQ!uw$HDS6x!#Re&!%qR$6yQ6uO2S6zQ!sb-{!sb%g02ILS6|g02JTS6}Q6uQ5!#hE,5LO1S6~!so$70O3S71Q6}Q6ZQ!tm$72Q2;Q2@O3S73O2S74!s}+KZS75Q6uQ2@Q4CQ!w]%!u@$76O1S77O4S78!u8,2[Q6YQ77!ts-79!sE&!so%5Y!so,!sj%:O1S7;O4S7<!so4;!so/=!so1[!so&!w-$7>O4S7?!sg4>!sg/@!w12Q6xQ6yQ7>O2S7A!sP/B!sP'|Q6}Q7>Q3\Q2LO3S7CQ!vB%D!t[,!sE%4CQ6uO4S7E!tS/g02LbQ6u!sB&F!s\02;!~'$vQ6AO1S7GO4S7H!tr/g02MTS7IQ6vQ5[O1S7JQ6v!#Xo31!s%~!s%h3eO1!s$~!s$2S7!$h|/S7LO4S7M!y24G!wA$EO1S7NO4S7O!y537GQ!w[%PQ2YQ6NO1O3S7QO3S7RO3S7SO3S7TO3S7UO3S7VO3S7WO3S7XO3S7YO3S7ZO3S7[O3S7\O3S7]O3S7^O3S7_O3S7`!#B_Y!#Vn4Q!#V_+g02NFS7a!#Bb8!#F<D5x!#By%S7bQ2oQ4b!sz%jS7c!szU5xQ5yQ66!sz&O6S7dO8!#C|:!#W0$S7!#Q'$nQ3\f0O2S7f!#W@%1!#ss%2ONS7g!#Z9%7h!#=4,?S7if0!#:^'fYO2!#Dt^!%i,&ig02OkS7jQ6V!#70$7kQ!s4&!#3=%2S7lO3O1eQ!#<s,!sG$wO4eQ6M!yr$WQ6{Q7_fI!#Da%!sj&zO2Q7lO3!sc5{!sc074Q7^!yLN!#~n$!#]34Po!wc$uQ1if2O2f!#I;'O4S7m!#I@'!y\9g02QMS7n!x|Vz!s+$!#]P$!#]|$!&8b%2S7o!#R`&4O2S7pO3S7qQ7p!x^$R1S7r!zY/s!t7H!#^[&3vO2O3S7tQ7rQ7q!zK'7!{F'Q!uC^!t2'70!t2%uQ7r!u_07o!#_v$7vQ4hO3S7w!#Lj'!t,E7v!sc&x!s}-!tA'5[O2S7yO3S7z!uJ+!|lCi2F4__x!#Eo$FS7!tr$1iQ!$${,f1!wK&|!s-&}!}=%~!sH%f0!vo$S80Q7|O2!#Me$!s@%1!u}$S81!so&2!#aq$82!#e<$83O!$tr&8!sA'4!s^%!uB$85O2!#f'/?!s+$FS86!#bR%!~8,;O!#b&$9i2G!#aT$7!s7%Gi2H!s7&!#b;$Hi2I!s7&!#bn$Ii2J!s7&!v?%Ji2K!s7&!vJ%Ki2L!s7&!#bQ$L!~n&!vD+7k!ua$!s1$!}z$72O2S87!u_&8!u_,7!u_&9!s]&5[!#JH$!~J474!~J18Q7]g02RXS8:!#Iy,!#vo0!s0,f=!#N$%!sB,!#fQ&!sK-0O3!#K&%8;!#9uv!#8]F!}~+!#8VA8<!u8+f0!u0%1!s>$=f0!#yi,!#hU%!s+$!#80SS8>Q57!#LP-!%&4$_Q2;Q3T!#bH$8?O2S8!x4$AO2S8Bg02SbS8!wN/8AQ4@Q!#|v+!$4#,8DQ!$4#/!sk%EO2S8FQ1TQ!sF3!tQ/!ye%GO2S8HO2S8IO2S8Jg02TES8KQ8DQ8E!s+$Ig02TnS8L!s4$DQ4Ip-0Q8DO2O3Q4F!~D&3n!vk$!$7k%3!$?;'2UTS8MQ3n!$=X$O1i2M1y!sM$!&0~$3S8N!z47!$<-&!ue,Q8AQ8Hg02V2S8O!tF&!s%/2N!tR/!s19!sJ$!t#$I!tn%VXS8P!t|+W;S8QQ2N!t|&4O2i2N1m!sc$Ni2O1n!s1$OS8R!vi$M!#jo&MO2S8SQ8@Q8GQ!tl81_!tlE1_!tl/Q!tg'Q8QQ1_!tb,!t]%!tX'T!x=%Q4KQ8?Q2;g02W_S8U!#`:%!s%%3TQ3T!tD:4G!#mK&Tf0O!#Vb&3S8V!$@H,S8WOBOBS8XO<O6S8Y!~CH!#w1$!y}%Z!#w1+8G!#eU'8H!#w1'8[!s/'\!#w1/8G!#w138]!#w1/!sk,!#w1%8^!#3f+8[Q5tQ5mf8!#vZ$8_!#3sD!#@/;XDS8`!#4777b!#4QC4gg02XhS8aQ!#oi'!yP%bQ1<O3S8c!#?o&8d!#?+,!t@:!#HCB!#@h/8eQ8dO7S8f!#GMC8g!tg$TQ7fQ3nf0!$?j$8!$d,%!w8$f1O2S8i!~6$!$1{%S8j!#GV/8k!#6K-fZ!#GW&i2P!#vs%!#6X$P!#6^WPi2Q!sm%3!#fM$Q!#6u$O4O3O6O8Q1rQ4\!&2H$8lQ8l!#`<&sQ8lO1S8mg02YKS8n!$1W,H!#<d&Pp+03cQ6SQ6TQ6UO4S8o!#Hm$8pQ2@O2O1Q4CO4g02ZKS8qQ8lf0O2S8rO3!#IN'ZmS8sf0O1Q7jQ8oQ77O2O3O2i2R2bs!w2$R!#=D68!#=D09Q7\!#<?Xp-0!{MX!z-;7bg02[j!sB7f3O6S8tO7S8u!#F{+!#NPCi2S4__p!#~h$SS8v!u%&!z:$!yz%wQ!#NF0!s+$SS8xf0Q4~!yw-W!#C>&!yfX!#NP+!#BU&7!#MQ%!#N8579!wi1<Q7[Q!#B&/!$8Y0!s0,f<!#B&%!sB,1!#B&&!sK,!#B&,y!#B&Y8<Q8=f0!$:,,!#@\azQ57!u+-!#?Q${Q8!u]/!#@91!$LE-8|Q!$LE/!sf%}O2S8~Q1TQ!sF4HO2S90O2S91Q8KQ8|Q8}Q8|Q90Q8L!s5$|!#?q&|!#?qA8N!wQ7!#}7&0!#?G1Q!#;$%92!wAH8ZQ8\Q8]Q!#9i6Q!#9b$8gQ8k!wS/!#V=1!#5YY!s+$!#5N5!#5F-8mQ!#5948pQ5Y!#4s'Q!#4d+Q!#4_0;!#4_$!#4Y<<!{n1=Q7Z!zn[vQ!~1$52!vD-V!~1r;!~1>=!uA1?Q7Y!~11!$BT&p,1Sf;!}}%!$CL$!}w&!s?$!}q,93!}qa!$B6$!uv_S94Q!$Se%!|}$95Q8C!s5&!}_'jQ3n!sH-6O2S97!s@2!}A$8O2S99Q8KQ3jQ96!s+$8Q8L!sO$j!}A&3j!}AD!va'!}5%!u[$!}/3:!}/l!#;Dn8e!#[aPkO2O3S9;Q7rQ!#Cw$8bQ10!#i'$3S9<!#Bx&9=!#Cq-!#B}D9>!v|$!#Bh&0O2S9?!#Y8+kO2S9@!%Nz$9AO2Q!#Bv19B!yr%!%[:%!yw-!#45~!#45:[!#45E>O2S9C!#48@?!}u1@Q7X!}5Z7eQ7i!vA%!#F3+!v8X!#4/4!u@$D!#42;@!u;1BQ7WfJ!sh1A!#fO:7B!sc1DQ7V!#4S0!#\Q&!#}<$LO2S9E!$HX&;O2S9F!#\J$5ff0!$#X'4S9G!#g>bQ!#fxC!#dV:!#eeB!|l%!#eOy2L!}x%H!t2$!#e3H!#d}%x!#ddK!s+$FS9!#VD$!wk$!#d=$9@!#d35!w|%JQ!#cv&8!%VJ$!#c`69K!#c`%!{/$<!#<8/G!s+$H!s+$I!s+$J!s+$K!s+$!#bq']Q!$U4-!#c#&9D!tU$Q!#bi&!#b^$9DQ3\!#b^:D!zY1EQ7U!#<-1!#34Af1!#3'<!$Vb'!~~-!zy'L!#=Y-p!$W;1!#fq+9!#Hc%!s@,!#Hb&!sI+!#=n,M!#Haa!u#+!#=saN!$il/!#=V$OQ8!uW-!#=}+sQ3n!sR3PO2S9Q!sE7HO2S9RO2S9SQ8KQ3sQ9P!s+$RQ8L!sT$s!#>/&s!#HJD!w64!#^r&!u~'2S9T!#>A1U!#>A~!#>A{!#rf$!#=p,V!#=pQ!$5:$TQ!#=f$80!#=\%X!#=\5Y!y`-p!&#,$!ye-!#=an!~f1!#=oF9C!~k%!}j<8p!#=d@E!#370FQ7TQ9!&,-&7kQ7k!#;H6F!s\1HQ7S!#I90!$:C%Q6Af0!$><0!t#$6A!~E,!$EY~!$EY;!t`&O2S9ZQ5yQ9Z!$EdB!u/'Q6AO!$R,aQ57Q6A!#ne3=O1S9[O2S9\O2S9]O2Q8CQ6AQ9]!#UC/!u,%^Q3n!sC%O2S9!&\A%!s<+!t&/1aO2S9`O2S9!s0$bO2Q8KQ9^Q9_!s+$bQ8L!s/$^!#3r%9^!#3rD!v$$!#3f%!t`%cQ9]Q9aQ!#mH^!#l['8SQ9\Q9`!#lP_!#kw-9[Q1aQ!#krM8VQ4=Q1a!#6B&aO2O<OBOBS9dO<O6!zv<!#kP$!w7%e!#kP+9`!#kP'9a!#kP'9f!s/'g!#kP/9`!#kP39h!#kP/!sk,!#kP%9i!|A?9f!#7M%!|GC!#iy\!|S-!#Dy?ZQ4g!#Ng/1:!#Ng$j!#E4+!}=<!{K5C!sf$S9kO2S9lO2O2!}U0!#N&~!#N&69CQ2;!#79$=!#N&>G!#[9BH!#6c0MQ7RQ4IQ4Xg02\NO2S9mQ3n!#Ku&JO2!s1'L!#DJ8M!sv1OQ7Q!#6zy!$8uV!#7-$!#7?%EO2S9n!$9$'!#7;EEO3Q!$8^&!#7Da!#PY2GO2S9o!s4'N!w}$!#Pa5O!v}1!$>p'Q9c!sv&9oQ9o!#<=6PO4eg02]4S9p!sf%O2O6!s$Cg02]US9q!sr0!$@O%wQ7`O3O4S9reQ9rg02^\S9s!sB$!tK-8o!'3:$6N!u#$!s/%!$A<&!$Ag'!$Ei'!$F<+!$Fa&!$G++!$GW&!$H2'!$HZ'!$I,+!$IU&!$J0+!$JX&!$K8&Q!$L@&Q6w!$BQ+!s$;S9t!s1,uf0O4Q!v,/8oQ9uO4S9veQ9vg02_jS9w!wS$!$m4&dQ2DO2S9xQ!'Lh$T!sD3FO2S9y!':329z!sQ6>O2S9{Q5gO3S9|Q4TO2S9}!$XT$bQ9wQ9zQ9}p+03a!s4$|Q4Tf7Q1FO4O4!%9`$!sx%9xQ1H!#ut+d!#ut-9~!#ut$:0O1!u#/!tr$Q7jQ9~Q6ZQ6sO1S:1O2!sL2{!sL+g02`EQ72Q6vQ2@O1O2S:2!sV&4T!#Pn$S:3eQ:3eg02aMS:4Q9~!ub&WQ2_!#vz$bUS:5O2S:6!%E<%:5Q1EQ6uO!xA$!s=0LQ:1!s=6MQ:2!'8\$:6!x]'S:7O3S:8eQ:8Q9wQ!#dV/1!%;UH!s%~!s%127O1!s$~1S:9O1S::O2S:;O2S:!&7{,3\Q2AO2S:=Q3nQ2AQ!sM%>O2S:?!sM&48!vX$!$Z~%4DO2S:@O2S:A!sn'!#QM0!si%BO2S:C!sH&!$4O2!wI%:9!tm%!sx$EO2S:F!sV'!#sl1!sI%GO2S:H!|%%:IO2S:JO2S:KO2S:LO2S:MQ9wQ3jQ:;!#|w~!#|wL8eQ8tO7S:N!#Pl+e!#\XGSS:O!#|R+9?f!|p$PQ8i!#|R5:Qf0Q3l!#gS+!#qD`!vY~!vYNtQ9=O7S:R!vY+!$1+D!#>?%!z?%S!#U4&:T!w9KU!w9+f1Q9!{~$V!$/a$!sy%W!wC7Xf0Q3j!wCjO4Q9wQ:?Q:L!s/$=Q:>!wW~!wWN!#YG@p!$430:Y!{_&Z!x+I!$4s%}!#C:&!wvJ[!|1,3[Q54f0O2S:!$4c$:]!#56&?f!%>i%:^!#eX5SS:_f0Q3h!#e[$+01n!|N~!|N~!|N4!|>C!#^A/:`O7S:a!|{J}Q4gQ!|p+!wuKb!|m/3[f!#^u%:cO2S:dQ3nQ:^!|x$!wk7ef0!xS%!%2Y$2S:f!wxk!}'&AQ:KQ9wQ48Q:@!#LJY:OQ:Qf0Q4:!%$5'+01P!yh~!yh~!yhW!%]9%9O2!#rJ4!#7gFf!yjRg!yj4!tJ$2!#7]$4D!yc9hf0Q48!win!yY&CQ:JQ9wQ3sQ:B!yYb3x!#g^1!#=l~!#=l~!#=l1VO7S:i!y'+!#=4Lj!#=4/XO2S:kQ!#=&8lf0Q3s!v^o!xO&FQ:IQ9wQ8DQ:E!vr~!vr8u!#DtUm!t=&8w!#Dj9n!$B>2Z!z#~!z#~!z#4!$Mp/!#DjLD!#4h+!w%Jo!zV/8h!#4&&:!#4&9pf0Q4}!w7m!zX&HQ4T!zX$|Q:G!#4%ZmQ!x~$!$=3/Y!x~~!x~<Q:oQ!vH$51!tYmO4!#X}'!#Y',!#Rf%g02c]S:q!#Y,%e!#Y,-:rQ6qO2S:s!#kK$:sQ::O!&[r%!#SO':qQ:rQ6rO2S:t!sO&t!sO>sO2S:!%p>%:uQ4D!sO;tO2S:v!sO&v!sx=76O2S:w!sO&w!{2%!sO8:O2S:x!sO&x!sO'!#ZW&!#Z]&yeQ:yeg02daS:zQ:r!#ZX%4GQ1iO2S:{Q2a!#ox%6qQ::O4S:|Q2WQ!s@0r!s@&}!s@4sQ4DO4S:~!s@4!vV$4S;0!s@376Q:DO4S;1!s@4:!s@&2Q2YQ:{O1S;!#`~0;4O2S;5eQ;5Q1FQ4TeQ4TeS;6g02ejS;7!xj&f!xj/;8Q;3O2S;9eQ;9Q9wg02g3S;!#zN,!s\%g!s\0;Q2ag02h;S;<Q2UQ73Q2[O4S;=O4S;>Q1TQ!si/!sV$Q!sQ&1!sQ&?O4S;@!sQ@C!sQ&AO4S;B!sQ?6}Q72Q5[!%0w$;CQ4kO4S;!vP$E!s_E!#^s'2KO1S;FO1O1S;GQ5[O3S;H!st&IO4S;J!stH6~O1S;KQ;GO3S;L!sg&MO4S;N!sgE9kQ;KO3S;O!s_&PO4S;Q!tHH;FO1S;RQ9kO3S;S!sg&TO4S;U!v#I9O1S;VQ;RO3S;W!sg&XO4S;Y!sgE2;Q;VO3S;Z!s_&!x/$\!#]m$;]O2S;^O2S;_O2S;`O2S;aO2S;bO2S;cO2S;dO2Q9w!#wn&FO2S;eQ3[Q5f!$`O$;f!#<r~!#<r5!#U<Q!$<l$}!$zk$;g!#Q8&;h!#<_I;i!tx&!#U9'3SQ:^!$@k$;jO2S;k!#<g5;l!#U=/20O3S;m!#9F^S;n!w0~!w08!#TOJ~Q7rQ!$h4+;o!vzKp!vz'd!vz$!vw%@O2S;q!yt&r!vz7sf0Q!#T?+!vz%t!vz_!&%r%!xM'7jQ;;!${i$;u!xX&vO2S;!{n%SQ;u!%f6$!tr%xO2eg02iAS;y!s_$3O2eQ2Up-0Q4s!}E&;=O3S;zg02jFS;{!}j04n!sK0|O4Q!sp%;|O2n010!s#$20101eQ;>eQ9wQ;@Q;d!}P,5\O2S;}!tn&!#j<'70!tt+~!yT~!yT8N!}^O!%+A+!yQI<0!yQ'!$r\'5!#G$7<1!#R<4XO3S<!$NB`!vj~!vj7i!vjI!%1E$!}@+!vjK3!vj'kQ3[Q81!%m[2!vj+4!#RH4!vj$5!vj_!}386uO2S<6!%,U%!{=&<6!{7,O2e!|3&71!|}7?O3S<7Q!|x<!sF$8!|x+<8!|x6@!|x%BQ;c!$Jx1!$B'&9E!|l%<9!$J='<:!#rv%<9!#Z2b!#ps'l!#KQ`S<!#tQ~!#tQ6!#pWJ!$Re$!zoT<!zo'V!wK$J!zo<=!#p=/lO3S<>!vh_O4!$F72!#9,4>O2S<?!$Qo%!zx'?!$R=$!zx2C!zx7AO3S<@!zx=!sF$A!zx,A!zx6B!zx%EQ;bQ!$#x%!tt'2A!%9t$<BO2Q;fO2S<!&eX$[!#H~%2S<DQ!&JW%2kJS<E!tW,1HQ<BO1S<F!$HS$4kO3S<GO2S<H!{TZ!#Z#n:YQ:`O7S<I!#]S+!%$t\!#Di&7yO3S<J!#@m&<KQ;o!zjES<L!#31%:\Q:cO2S<M!wO0:^!wO&NO2S<OQ;r!{&1S<P!$Yc&+020O2S<Q!zz_Q9wQ<DQ<!#ZNZ!$;PB!#:8@y!vq$|!vc&!$;+;<D!$:p`S<Rg02lJS<S!zt,<BQ4C!#Km~!#Km@<K!#5-JT!#K2+<O!#4~6UQ!#Jc`!#J`~!#J`^!|y$<J!#Nd$<V!#8cWW!#Jk2<NQ2;!#6s%!vk7XQ!#JT`Q4@g02mYS<YQ2!&%_&CO!&L4'3!&0=&<Z!%tS+<YQ3TQ3[g02n3!s]+!%}>,!&TE3!}^~!}^567Q7r!&T[E<Z!}^aO4S<[Q!&TB'<BQ4uO2S<\Q!&T>%SQ<BQ8?O2S<]O2O2S<^p+02Jf1g02nUS<_!sa-tQ1<f1O2S<`O2S<aQ3nQ<`Q<]O2S<!%s&%!s<+!t%%2;!#bW%<cQ8KQ<aQ<b!sJ3!$T^-;O1S<dO2S<eO2Q8MQ<aO1!$V5@<`Q<`!$SY%!tg%fQ<]Q<e!$U?83S!$U?D!sJ$Q!%Bi73S!%Bi9<gQ<B!vE$!tX%BO2Q8?Q<dQ8WOBO<O6f0O4Q<c!#=W\!~{6!$qTD!#=0V<JQ7rQ7o!z]+!#9j?oQ4gQ<V!#~Z4!tIW!&98'7pO3S<h!tWT!#5;%h!sg&i!te+S<j!#5:G!z&'!#?'%SQ60!#?$%kf1!#rg&3SQ<k!#3}%l!#kX&3[Q7|f!$$7%2Q7}!{`%m!#5l3Ff0!|\&<O2p,2spf:O3S<n!~J_i2T3Hx!#35$TS<o!z^&!&_B%O8!#p'2!#YX%!uQ%pO2Q;!+$^%!#En&Q!#Ei2pO1g02o<S<qQ2?Q2@!$~A%S<r!#E{%!#HE%!#Gz0;CO4!#HN4DO3S<s!#HN<!sF$t!#HN+t!#HN5E!#HN$JQ;a!#HN5;GO2S<u!#8x$<B!%F%&<v!sO&!#i`$2S<w!uf:uO1S<x!#HQ-yO2S<z!#HQ~!#HQ2!#H2p!#{V$!v7%{O3S<!#DX&S<}!~qG!#>l+!#HgE~!s^$!#H\3!tL$=0O2S=1!w`$N!w`&!#Hd/=2Q!#HVewQ<y!#=v~!#=v:<{Q7rQ7y!#=vCw!#HVa=3Q!#HQ/u!#HQ~!#HQD}!#DtI=4!#HQ+=1!#Dd5=5!#HQ~!#HQ~!#HQG|!#HQ$=6!#HQV=7!#HQ2=0!#HQ?=8!#HQb!#Ds/u!#Ds$=9!#Ds,u!#Ds$=:O2O2S=;!#Ds%Q!#Dn+u!#B{$=<!#D&%=:O2S==!#9i$!s<+!sr%!#Dd'=>Q8KQ=<Q==!sJ3<dO2S=?!#DT$=<O!#DTG<fQ=:Q=?!#DI_<g!tN$u!#Cp&u!#Cp8=>!#Cp~!#Cpj|!#B?S=6!#Cp4!#B9]!#8]$@!#B9/=@!#B9$=AO2O2Q!#Ax6Q!#Ac`!s+$TS=B!#A\I!tt%!#Q+%<p!#:P%Q1TQ!#>|:=CO1Q!#A_$5[!sf$O1S=D!#A_?H!#A_6IO3S=E!#A_<!sF$F!#A_'=F!#A_5J!#A_$NQ;`!#A_6KO2S=G!uS&u!#A_&=H!#A_&K!uv&I!ua:GO1S=J!#A_,=!sx$L!#A_~!#A_~!#A_'!u=$MO3S=N!#A_&=O!|`G!#A_N=PQ!#A_8!tL$QO2S=RQ3[Q=0!#A_7S!#A_e=IQ=K!#A_~!#A_:=MQ7rQ<{!#A_B=I!#A_bT!#A_/=G!#A_~!#A_C=O!#>&JU!#A_,R!#=r6V!#A_~!#A_~!#A_F=N!#A_%W!#A_WX!#A_3Q!#A_@Y!#A_n=G!#A_%Z!#A_+=G!#A_%[!#6a$\!#A_3=G!#A_%]!#A_&[O2S=!+8h%!s<+!sr%!#A_+_Q8KQ=]Q=^!sJ3!#A_$`!#A_%]O!#A_K[Q=`!#A_b=G!u}$I!x;$G!#A_9_!#A_~!#A_i=N!#A_TW!#A_pKO2S=a!#A_0a!#A_%b!#A_~2TS=c!#A_J!tt$d!#?2$=C!#A_,!#>|;d!#A_';G!sf$O1S=e!#A_?L!#A_6MO3S=f!#A_<!sF$g!#A_+g!#A_5N!#A_$QQ;_!#A_59kO2S=h!uS&!'2e&S=!wo'!$EX$2S=j!ua:hO1S=k!#A_-lO2S=m!#A_~!#A_~!#A_&!v7%nO3S=!|0'S=p!|`G!#A_OqQ!#A_7!tL%rO2S=s!w`$Q!#A_7t!#A_fjQ=l!#A_~!#A_;nQ7rQ=M!#A_Cj!#A_bu!#A_0h!#A_~!#A_Dp!#>&Jv!#A_,s!#=r6w!#A_~!#A_~!#A_Go!#A_%x!#A_Wy!#A_3r!#A_@z!#A_oh!#A_%{!#A_,h!#A_%|!#6a$}!#A_4h!#A_%~!#A_&|O2S>!'kW%!s<+!sr%!#A_'>1Q8KQ=~Q>0!sJ3<dO2S>2!#A_%~O!#A_K|Q>2!#A_ch!u}$!#A_$h!#A_8>1!#A_~!#A_jo!#A_Tx!#A_o9kO2S>3!#A_/>3!#A_$>4!#A_~2TS>5!#A_I!tt%6!#?2%d!#A_-!#>|9>6!#A_+K!sf$O1S>7!#A_?O!#A_6PO3S>8!#A_<!sF$9!#A_'>9!#A_5Q!#A_$UQ;^!#\@6RO2S>:!uS&h!#A_&>;!sO&!$_P$2S><!ua::O1S>=!#A_,>>O2S>?!#\@~!#\@~!#\@'!v7$@O3S>A!#A_&>B!|`G!#A_N>CQ!#\@8!tL$DO2S>E!w`$r!#A_6>F!#A_e><Q>>!#A_~!#A_:>@Q7rQ=n!#A_B><!#A_a>G!#A_/>:!#A_~!#A_C>B!#>&I>H!#A_+>E!#=r5>I!#A_~!#A_~!#A_F>A!#A_$>J!#A_V>K!#A_2>D!#A_?>L!#A_n>:!#A_$>M!#A_+>:!#A_$>N!#6a$O!#A_3>:!#A_$>P!#@}%>NO2S>!+yD%!s<+!sr%!#A_+RQ8KQ>PQ>Q!sJ3!#A_$S!#A_$>PO!#A_J>NQ>S!#A_b>:!u}$I!x;$:!#A_9R!#A_~!#A_i>A!#A_S>J!#\@pRO2S>T!#A_0T!#A_%U!#A_~2TS>V!#\@J!tt$W!#?2$>6!#A_,!#>|;W!#A_'9k!sf$O1S>X!#A_?S!#A_6TO3S>Y!#A_<!sF$Z!#A_+Z!#A_5U!#A_$YQ;]!#A_6VO2S>[!uS&:!#A_'\!#A_&V!uv&]!ua:[O1S>^!#A_-_O2S>`!#A_~!#A_~!#A_'!v7$aO3S>b!#A_'!|`H!#A_O!s^$!#A_5!tL$eO2S>f!w`$D!#A_7g!#A_f]Q>_!#A_~!#A_;aQ7rQ>@!#A_C]!#A_bh!#A_0[!#A_~!#A_Dc!#>&J!%#9,>f!#=r6j!#A_~!#A_~!#A_Gb!#A_%k!#A_Wl!#A_3e!#A_@m!#A_o[!#A_%n!#A_,[!#A_%o!#6a$p!#A_4[!#A_%q!#A_&oO2S>r!#9d%q!#A;,[!#A_,sQ8KQ>qQ>r!sJ3!#A_$t!#A_%qO!#A_KoQ>t!#A_c!u}%!#A_$[!#A_9s!#A_~!#A_jb!#A_Tk!#A_pVO2S>u!#A_0!%,I%>v!#A_~2TS>w!#A_J!tt$x!#?2%W!#A_-!#>|:x!#\@+R!sf$O1S>y!#A_?W!#A_6XO3S>z!#A_<!sF${!#A_+{!#A_5Y!#A_$\!%K:%1TQ!%9y$>[!#AL'!+~H&!%;5$2S>}!uN99FO1S>~!#AL,?0O2S?1!#AL~!#ALT;h!{_G!#@^N?2Q!#@^';k!v\$e!#@H6?3!#@Hf}Q?0!#@H~!#@H:4hQ7rQ>a!#@HC}!#@Ha?4!#@H/9FQ4CQ!%=7~!%=7`zQ1iQ;g!#=N$?5!#=NV?6!#=N2;j!#=N??7!#=Nn9F!#=N$?8!#=N+9F!#=N$?9!~c$?:!#=N39F!#=N$?;!#<l%?9O2S?!+Vh%!s<+!sr%!#=N'?=Q8KQ?;Q?<!sJ3<dO2S?>!#=N$?;O!#=NJ?9Q?>!#=Nb9F!u}$IQ1iQ9F!#=N8?=!#=N~!#=Ni;g!#=NS?5!#=No2;O2S??!#=N/??!s=&@!#=N~2TS?A!#=N=!%E:$>x!#=;-!#:k9;v!#=;+V!z}%1S?B!#=;?Z!#=;6[O3S?C!#=;<!sF$D!#=;'?D!#=;5\e!%^,1!s$'g02o\S?E!t&0!%Zy$!t,$O2S?FQ;=Q2WQ?FQ;?!s/'A!s/'D!s/'I!s/'M!s/'P!s/'T!s/'X!s/'[Q2YQ?F!&<B2S?G!s/'HO4S?IeQ?Ig030eS?Jp,2fxQ1Ug0321S?K!'e587:O1S?!'oH0?!-Kx$UQ2[!s/&4k!s83!s/5!sJ5!s89YQ2UO1O3S?N!uD1!u?%OQ2WQ1sQ:5O1Q8qQ:5Q77O2S?P!s?6!{I$Q!s?6>O2S?R!s?56uO2S?S!sX6GO2Q2Y!s<'O1S?T!te/UQ:7Q;4Q?Hp+03hQ6QQ6R!%]K$Q1!,rE/g033?S?VQ6vQ20O1S?WQ2W!tK$Z!+%<%!s4+!-+s'?X!s<&72!sE,4<O1S?Y!s7-=O1S?Z!s7->O1S?[!s7-?O1S?\!s7-BO1S?]!t+'>!s@,68O1S?^!s7'u!s/&:!tn+vg034HQ1!-fz'?_O1S?`!sr'G!s/4J!t+-a!u_/6b!s40cO1S?a!s7-dO1S?b!s7-eO1S?c!s7-fO1S?d!s7-g!sx0h!s40i!s40j!s40k!s40l!s40m!s40n!s40o!s40p!'pO$!yA$3!s$AS?eO3S?f!sLCgQ2Wg034fS?hg035lS?i!%^4%4CQ?d!&B_$?hQ!s=%;V!s=$c!s=3R!s=$b!s=29k!s=$a!sT3K!s=$^!s=3GQ!'kh$4CO1!sB2!'l+$?X!&D#$?h!#4B4jQ?L!vI${Q!%iJ'!%i9'!%i$'!%ho'!%h^';!{a%!%hg,2|Q:D!&EO%!s=/!%3o%!sB734!s=84<!s=9=!s=9>!s=9?!s=9B!s=9C!s=868!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=%;!~c<!s$WS?kQ2WQ;<Q73!s/'1!s/'C!s/&;!s/+H!s/'L!s/'O!s/'S!s/'W!s/'ZQ2YQ;<!~A5l!s/'mQ!#A4';<O2S?nQ!%k{$!tL%73!u}%!s=01!s=&YQ?n!t%%S?oQ?l!sq&!s%%:5Q1iO2S?pQ4GO2S?qQ:5O2S?rQ2aQ!s4$!s/$pQ4GQ2a!sV%!'wA$O4Q4=O4S?sQ7G!tN&!s\C3\O4!#Y?$!&R_&!sYA6uQ5[!sY'7>!sYKY!sY+;!sYJ2@!sY+7!vS&r!wV,S?tO3O9S?uQ9uQ4IQ2_g0372S?vQ4\!&Y|$2S?w!t&$!s9+Q!sU$O4S?xO2Q1@Q?wg038;S?yQ1UQ?KQ?MQ4kQ?OQ?Ug039<S?zQ1|!#A9%3U!tj$QO2S?{Q?HO5S?|Q!&[;&8Q?xO3dQ4lg03:HS?}Q16!'#m$6f1O1Q1!&W{$6f2O1f1f0!&e='4tf3!+w~$t!-i1$O3S?~!#L#$!sI,2f1!sI%2f0O2!sc&6f3O1!sA$!+1f%S@0Q?~!sB&4O1!t$$!sB&g03:f!+uG%3f0n20!#Iv&12!s-%0i2U2b!#LF$Ui2V2b!'MV$V!s+$OS@1Q!uM4@!#Ms$U!s+$V!s+$OS@2f0Q1<Q1}Q1HQ1|O1S@3!&nW&|!wC%!uM$!sK%!uO$Q1<Q@3O2O3dO4i2W1!',\$WS@4f4f3!u/&L!+6N,Tg03;JS@5!%|>%i!%|>-@6g03<OS@7Q?uO1S@8!w9%TQ2T!#NI%!-o&$3=SS@9g03>[Q:7g03?cO2S@:Q@8O2O2Q2[O3S@;Q!&^|&!wP%S@<!&_0%kf!+6-4!ti$@fS@=!#MH+@6Q?uO4!+8I4i!+8I1!sA&!+Wv$7jQ!u@$AjS@>!u@&?O2O1g03BlS@@Q@6!sc%g03D3S@A!sK&BO3!su$!#PS$!#Qc%2O!,V3-TQ!vY+j!vY0CQ!vL0!us+!uj+!,q<61TQ!ue0C!ue:j!ueCCQ!uX%Q@@Q@C!su'!uF9!+<LI!,?D1S@D!+?29!,?GG1!+<I+!+//$@EO3S@FQ!+<MFn!yT%GO!,?`]!x'2l!x'0H!x'=@GO3S@I!w}@H!w}/@D!we5H!we/H!we;!to0m!to0JQ@8f1!to5!vA+o!ytFJ!yt:m!yt:1!u5'J!u5/J!u59!ylI4!,CJ1S@K!yl94!,CMG!yVI4!#4+%L!yV_!w_+o!w_0MQ@8f3!w_51Af6!tD%NQ!tG4!w_2!s~$40!s~0O!yi0K!wZ+4!wZ'O!wZ/O!wZ;!tc47!tc%P!v8&3!yME!tl%1!tl0Q!y`941!y`:5!u+'Q!u+/Q!u+7!y^J!,G-1S@R!y^:4!y^n!,G1`f0!wS39!wS%S!t,&5!s5%T!wVG4!wV0U!yD0R!w>+8!w>'U!w>/U!w>9!t575!t50V!xe:5!xe:9!tM'V!tM/V!tM5!xcJ!,Iw1S@W!xc:8!xcn:!xcc!vt57!vt0X!x'0W!v\+<Q!&xp,48!sZ0Y!vo/Y!vo7!vZ39!vZ3Z!t7+=Q1H!#b]$@[g03E6S@\Q!s%4!sc&<Fg03F8S@]Q4C!#Ed&!vG$9Q2R!u}&3Q<xQ!sH8<!sH+=J!sH8!,$_$5A!/5v$@^!sV,k!sV?!/9=%@_!sV+>=!sV?I!sV&`!sV,^!sV?!/;8%@a!sV,~!sV?Q!sV&b!sV+!w_%S@c!#u?+!x`%!wO2!x`+9!x`0dQ?W!x`+d!wS&?j!x`>!,|j1S@e!t7+>Q@[Q!xS@!uR6:!xND:!xND:Q!x@C:Q!x2C:Q!w|C:Q!wnC:Q!w`4!~?%ef0O1Q@cQ@1Q!#NP&21Q@!$8F&20!#NH121!#NH+[O!#NH$!#NC&f!#89&B!sP$0!,0f&<!sm$dO3Q@[O3S@gQ!+}7$@!#~7$!x73!,U]1S@h!x7+@f0!x6T<!x6D<!x6D<!x6D<!x6D<!x6D<!x6D<!x6-S@i!x9+012>f1Q21f0O6!vp5;!vp3j!vp+?!x]$!vqR;!vqD;!vqD;!vqD;!vqD;!vqD;!vqD;!vq0k!vq'+046Q1Sg03G5S@l!+qt]!s['2dsQ<B!tP6=!vl&S@mO2S@nf0!$9\w!$2Y@}Q7rQ!&-{'!$&M@Q1iQ3[Q60Q<kO2!$%o$!,%41!$%oXS@oQ3[!,J7+QO2S@pQ<BO2eS@qQ5eQ4!%G^$G!$'j%<B!+8F'S@r!&w+%!#\y&s!vf~!vf:!&$b$!+CQI!vf&<lf0!vep!s{$]!v'&eS@tQ3UQ1tQ@nO2g03HES@uQ4CQ@mO2O6OC!/UZN!~x1nO3S@vQ@v!+l0$<Q!|8`!#3|A>!#3|,S@w!|`&u!sP9<!|`%xO2S@y!|`~!|`C|!|`R=@!|`rzQ3[Q@pQ<u!xz${!|S7u!|S-|!|S2}!vY~!vY:=6!|SU=A!|Sv=:!|S,~!|S'yO2Q!|N&x!|NXQ@wQ<xQ@yO3SA0QA0!|Kk!|NB?!#9^&A1O2SA2O3SA!#=U9?!#=U,SA4!|y%=G!sP8!#=]$SA5O2SA6!|y~!|yB!%^`'!|yLa!|yqA7!|y&=GO2eSA8!|y6=G!|y,A9!|y1A:!|y~!|y;W!|yVb!|yw[!|y+A;!|y&A6!|y+A5!|yYA4Q=JQA6O3SA<QA<!|yn!||B@!#:L-A=!|v9@!#:G&A>O2SA?O3SA@!#GV8@!#GV,SAA!}I&h!sP9_!s{%BO2SAC!}I~!}ICo!}IR>3!}IrD!}I'h!yp$E!}I7h!}I-F!}I2G!}I~!}I;x!}IU>4!}Iw|!}I,H!}I'C!}I,B!}IZAQ=kQACO3SAIQAI!}Iq!}LBA!#QpCA!#;A/J!}C9A!#;<'KO2SALO3SAM!#Q|8A!#Q|,SAN!}n%>:!sP9`!s{%OO2SAP!}n~!}nB!%>Y'!}nLT!}nrQ!}n&>:!z=$R!}n6>:!}n-S!}n2T!vY~!vY:!%7w$!}nRU!}nv>N!}n,U!}n'P!}n,O!}nZNQ>=QAPO3SAVQAV!}nt!}qBB!}qDB!#\cCB!#<3/W!}h9B!#<-'XO2SAYO3SAZ!#\o8B!#\o,SA[!~;&[!sP9a!s{%\O2SA]!~;~!~;Cb!~;Su!~;r^!~;'[!zb$_!~;7[!~;-`!~;2a!~;~!~;;k!~;Vv!~;wo!~;,b!~;']!~;,\!~;Z[Q>^QA]O3SAcQAc!~;w!~>BC!~>DC!~>DC!#g{CC!#<}/d!~59C!#<x'eO2SAfO3SAg!#h/8C!#h/,SAh!~`%9!uV9!#h7$SAiO2SAj!~`~!~`B!'4M'!~`K??!~`rk!~`&9F!{/$l!~`69F!~`-m!~`2n!vY~!vY:!$ue$!~`Q?@!~`v?9!~`,o!~`'j!~`,i!~`ZhQ>~QAjO3SApQA!sJ%O<g03IUSAq!$--F!-rd1SAr!$--9F!$--mHf!y8$s!$-1YfHQAq!uJ>E!$1b9IQ!0AA+At!u[7!/U4/!$4r'IQ2<O2SAu!0>v-Av!sJ3>O2SAwQ2BO3SAx!sD3!0>;'Ay!sA3!0>,5Az!sK3HO2SA{Q@E!u-%!sA/MO2SA|Q2PO3SA}!sD3!0<m,A~!wY31AfK!wS$B0!wb&!/W;V!#9'4!#9-AD!te$SB!tH$2O2SB3O3SB4!#9:8D!#Yh&B5O2SB6O3SB7!#9C8D!#OK&B8O2SB9O3SB:!#9L8D!#Da&B;O2SB<O3SB=!#9R8D!#9R&B>O2SB?O3SB@!#9R8D!#Db&BAO2SBBO3SBC!#zd8D!#9S&BDO2SBEO3SBFQ9w!{75D!{7:HQ21QBF!$0,'!0IPOQBFQBF!#39%SB!,d=$4QBF!t@$O2SB!,bE$5QBF!-=i&SBI!yu0H!|$%BJ!|$/BK!sJ3!vT$L!|$%BM!sD3!t:$N!|'%BO!sD3FO2SBP!|-3BQ!sN3HO2SBR!|-$SBS!sD3MO2SBT!|1%BU!sD3!zJ$V!|4'BW!|46J!|4%X!x&&F!|45SBYQ2^Q!0CF&QBFO3SBZO2SB[O2SB\O2SB]O2SB^O2SB_O2SB`O2SBaO2SBbO2SBcO2SBdO2f8Q9wQBGQBdf0!s1$HQBcQ9w!,d1$QBF!'%-%B2O5Q1T!s=-u!s=$5O5SBe!s@0!&ES$B8O5SBf!s@1h!s@$;O5SBg!s@0!%hm$B>O5SBh!s@1[!s@$AO5SBi!s=,!%5C$BDO5SBjO2SBkO2SBlO2SBmO2SB!#zk$IoSBo!sX$C!u>+Q9FQBEQ!s>&@!s>,>[QBB!s>'=!s>-:QB?!s>':!s>,=hQB<!s>'7!s>-GQB9!s>'4!s>,<uQB6g03K=SBp!#4b&B!sF,!$#u~!$#u8JQ5y!$']N1@!s]$kQ<k!zP$!#CykBq!utZ<TQ<U!'RC0MO3SBr!t]a!$+JZ<WQ<X!'O~0!t]$!%9y`3[Q<]Q2OO2SBueSBvO8QBsQBv!ttZ=4Q=5Q!vBcw!#He2@|!%<t%012OSBx!tl[7Q=8Q!vQe=!%c5$SByeSBz!#G1%B6O2SB{!#G4%!#=|$|O6SB}!uD0!+m$$<]Q<uO2SB~!uU&<B!#?p'OSC!#N`x!+r<V!$2v$!$+|,!$%vD<!%kr,!~VD!v,&lQ=@!&%j%AQ<k!v&%!#L+l53Q!w0%=:!w0&eSC1QB{QB|O6O=!{ZaUQ=V!{ZcC2!{Z3A9!{Z/C!,/>Z=XQ=Y!{Zg!%QC$SC4eSC5!{Z'9O2SC6!{Z'8O2SC7O6SC8!{Z9=GO2SC9!uU&!{Z1:!{Z~!{ZW!$'],!$$WD!{ZZa!{Z&b!{Zy!w0%=[!{Z,;QC6QC7!{ZevQ=w!{Zd<!{Z4F!{Z0!%IbZ=yQ=z!{Zg!#9m$SC>eSC?!{Z'<O2SC@!{Z';O2SCAO6SCB!{Z:hO2SCC!uU&!{Z1D!{Z~!{ZX!%KyH!#~h$!{ZY>!,&c%>4!{ZzC!x$&!{Z+EQC@QCA!{Zd>HQ>I!{ZdF!{Z4S!{Z0!$+#Z>KQ>L!{Zf>!'2s$SCHeSCI!{Z'?O2SCJ!{Z'>O2SCKO6SCL!{Z9>:O2SCM!uU&!{Z1N!{Z~!{ZW!$#Z,!#|TD!{ZZT!{Z&U!{ZzM!x$&!{Z+OQCJQCK!{ZeiQ>j!{ZdP!{Z4`!{Z0!+nzZ>lQ>m!{Zgo!{Z&ReSCS!{Z'BO2SCT!{Z'AO2SCUO6SCV!{Z:[O2SCW!uU&!{Z1X!{Z~!{ZXb!{ZIk!{Z^!'D,%>v!{ZzW!x$&!{Z+YQCTQCU!{Zd;iQ;l!{ZdZ!{Z4m!{Z0[!tlZ?6Q?7!{Zf?!#J}$SC\eSC]!{Z'EO2SC^!{Z'DO2SC_O6SC`!{Z99FO2SCa!uU&!{Z1b!{Z~!{ZW!#ys,!#vmD!{ZY??!{Z%?@!{Zza!x$&!{Z+cQC^QC_!{Z$9wQBeQBnQ!#bv+!#W1%!#bv3!s>'!#bv2!s>+!#bv1!s>'!#bv2!s>+!#bv$pQB4!'=8&!s>$!xpw!xYA|Q5y!$]SN!#bV$=@Q=@!#bVpCdQBwQBzO8!s-%QC2Q!#Ru7=:!#Ru%eQ!#Ru%u!|U/f!|U~!|UQ!#Z|$!#RuP|!|UT=A!#Ru-=@!|Uw!w0$=[!w0&eSCg!#Ru-!wt%<Q!#O77=:!#O7%hQ!#O7%!wt0i!wt~!wtX!#O7O!wtX!#O7,!wty!w0$=|!wt,j!#O7-!wt%FQ!#KQ7=:!#KQ%kQ!#KQ%!wt0l!wt~!wtW!#KQP!wtY!#KQ+!wty!&0J$N!wt,m!#KQ-!wt%PQ!#Gk7=:!#Gk%nQ!#Gk%!wt0o!wt~!wtX!#GkO!wtY!#Gk+!wty!w0$>o!wt,p!#Gk-!wt%ZQ!#D,7=:!#D,%qQ!#D,%!wt0r!wt~!wtW!#D,P!wtX!#D,,!wty!w0$?9!wt,s!#D,1fQBm!#D,+!$%d&!#D,2!s>+!#D,1!s>,!#D,0!s>+!#D,%pQB7!'?F&!s>$!#Cm~!#Cm7=NQ5y!$pGN!#Cm%aQ=a!#CmqtQC2QC5O8!s-%!#>w<[!#>w%u!|=$FQ=G!|=/v!|=~!|=RW!#>wS!wO+!|=Nb!#>w/a!|=w!w0$=|!w0&eSCw!#>w,!wt&!#>w:[!#>w%x!wt$S!wt2y!wt~!wtW!#>wO!wtZ!#>w,!wtx!w0$>N!wt,z!#>w,!wt&!#>w:[!#>w%{!wt$`!wt2|!wt~!wtX!#>wN!wtZ!#>w,!wtx!w0$>o!wt,}!#>w,!wt&!#>w:[!#>w%~!wt$m!wt1D0!wt~!wtW!#>wO!wtY!#>w-!wtx!w0$?9!wt+D1!#>w1gQBl!#>w,!$AC%!#>w3!s>'!#>w2!s>+!#>w$pQB:!'<F&!s>$!#>_~!#>_8oQ5y!$}]N!#>_$>3Q>3!#>_pD2QC<QC?O8!s-%!#9i<|!#9i$D3!#9i&h!{}/4!{}~!{}Rx!#9iTo!{}T>4!#9i->3!{}v!w0%>N!w0&eSD5!#9i-!wt%!#9i:|!#9i$D6!#9i&!wt07!wt~!wtX!#9iO!wtY!#9i+!wty6!#9i&!wt'8!#9i-!wt%!#9i:|!#9i$D9!#9i&!wt0:!wt~!wtW!#9iP!wtX!#9i,!wty9!#9i&!wt';!#9i1hQBk!#9i+!$Sl&!#9i2!s>+!#9i%pQB=!'48&!s>$!#9Q~!#9Q7>AQ5y!%,@N!#9Q%TQ>T!#9Qq<QCFQCIO8!s-%!#4[;>N!#4[%=!#4[%>:!{e/>!{e~!{eQ!#8|$!#4[O!wO+!{eNU!#4[/T!{ew=!#4[%!w0%eSD?!#4[-!wt%!#4[9>N!#4[%@!#4[%!wt1A!wt~!wtW!#4[O!wtY!#4[-!wtx@!#4[%!wt+B!#4[1iQBj!#4[,!$a/%!#4[&pQB@!&~t&!s>$!#4C~!#4C8bQ5y!%/HN!#4C%uQ>u!#4CqCQCPQCSO8!s-%!{M=o!{M&D!{M'[!{M/E!{M~!{MRk!{MUb!{MUv!{M0u!{MwD!{M'[!{M&F!{M-BpQBC!&pR&CQBD!{+~!{+:;gQ5y!%'lN!{+%??Q??!{+rG!zv$]!&n9$!s$'QBHe!~m$IQBbg03LYSDHQBC!$rx$!~l&DHQB@!s8&!#@C$DHQB=!s8':QB?!s8$:!s8&!#js$DHQB7!s8'GQB9!s8$4!s8&<uQB6QD!&>P&!s;&BQB3fh!|i01=Q1TQ!+gL13Tf1O1O2O2O2Q!2%V&!vL$3!||'IQ1=Q!+gh$gf1Q!+\r2!$8,&3O2SD!$I='2O2SDKO6QBs!tS03[Q@r!$:K-DLQBvQDJQDKO6SDMO9!u'6!+K\1!u'/SDN!2'x'!$|CAG!%6K'SDOf1O4!2+F%!uk5Q1=Q=;g03MhSDP!sq6F!$uj$DQO2SD!s0$S!tH+f1!vI'=BO2!/Y_%!vK'!$aM%QBwQB}!ub9!+3_0!ub1T!ub/!ue0DOO3SDU!$~_8G!%8s'SDV!upE\Q!uk;!%#M$DWO2SDX!tN1SO3SDYQ<xf1QDPQ!v/9cO2O5!v12!$0,%!$4s$!v19!'t10!v11Z!v12Q!u{%DVO3SD[!%%<8G!%;Y'SD\!v-E}!v-;!%&&%D]O2SD^!tK$Y!tK$XO3SD_Q=J!v'&XQ!v9C>5!v9%!v;3!#nS$!#sA$!v;8!'\e1!v;1`!v;4!v0$D\O3SDa!%'~8G!%>L'SDb!v;D>O!v;<!%+l$DcO2SDd!tK$_!tK$^O3SDeQ=k!v,&^Q!vIRV!vI'!vK3!#Z?$!#_,$!vK9!'EQ0!vK1f!vK4!v@$DbO3SDg!%-x8G!%L['SDh!vKEp!vK<!%/f$DiO2SDj!tK$e!tK$dO3SDkQ>=!v/&dQ!vY`w!vY,!v[3!#KI$!#P7$!v[8!'2^1!v[1l!v[4!vP$Dh!&,\:G!%DS'!vUD?:!vU<!%2j$DmO2SDn!tE$k!tE$jO3SDoQ>^!v'&jQ!vcm?A!vc/!ve3!#Ak$!#FY$O9Q9wQBKQBag03O0SDpQ1=QBJ!&=;/D!&=;-Dqg03ONSDrQ?g!#7]&1!%2]'fDQ2<O1SDsQ4!07+$!%2v&2SDtO6QBKQ!06h+1SO!06g1!%3K&!t|$>QDtQAuf0O6SDui2X1!#A+$X!u+$MQB`Q!u#&L!u#&DqQ!tg&>!tg&2BfDQ2>O1SDv!ta&2BO2SDwO6QBM!t[&2B!tU/2B!tO,wQAw!tO%x!tJ-OQB_!u>'!%7r%!%=w$!uB-J!sk'SDyp+04BQBNf@Q2DQ4I!&bE$Q2DQ2Z!z`'zO6!t&$QQB^!t&3F!t&2!%5c/!t4'{p+04AQBPf@Q2F!t4-F!t4-|!t4&SQB]!v\'R!v\4H!v\&@EfDQ2HO1SD}!v\&@EO2SD~O6QBS!tu&@E!tk/@E!v\,~QA{f0O6!vY-UQB\!tG'T!tG4M!yf+Q?_O1SE0fDQ2MO1SE!-fD$=QE0O2SE2!04N'BTQE0O3SE3!t]&E0!x;0P!t]+!&@~,E0Q2P!&hH&!/zA'!s%$!/dc/!&A?0E0!&A?'2PO!&A?-QA|!y<$E4!ua-WQB[!tb&B!{N/!%9_%!w~&E5p+04?QBVf@Q2R!w~-R!w~,E6!w~&YQBZ!%::$fBf1g03PRf1Q2ZQ2ZQ4lf0O5O2i2Y2Hr!t,$Y!s+$0SE7g03Q]SE8!%:?,C!#Im%!s;0@!#Ip%!s;0=!#Is%!s;0:!#Iv%!s;07!#Iy%!s;04!#I|%!s;-!#4f&BQB3g03Rk!s@+O2SE9QBsQDMg03T7SE:!0BZ$Q2b!#J1$QDJO1Q!&9-%A!&8y%E;!#I?55f!#I?'E<!#O{~!#O{8!&8h%~!#O{K!$YB$61!#SFp!$]G$5f!vE$=!#L;&O7O9!#I^$Q!w$0uQ3TQB{O1Q!&3N$2A!&3N%E>!w$4|!w$0?!#{s~!#{s96!w$U=A!w$w=:!w$'@!%0''7O9!$XJ%!w$/=GQ3TQC6O1Q!&,U$2A!&,U%EA!w$3A9!w$0B!w$~!w$;W!w$Vb!w$x[!w$'C!$WZ'!w$$<QCB!w$1h!w$$@O1Q!&#4$2A!&#4%ED!w$4F!w$0E!w$~!w$;x!w$U>4!w$x|!w$'F!$>m'!w$$FQCL!w$0>:!w$$JO1Q!%xF$2A!%xF%EG!w$4S!w$0H!#h1~!#h19J!w$VU!w$w>N!w$'I!$'6'!w$$PQCV!w$1[!w$$TO1Q!%q3$2A!%q3%EJ!w$4`!w$0K!w$~!w$;k!w$Vv!w$xo!w$'L!#te'!w$$ZQC`!w$09F!w$$^O1Q!%iS$2A!%iS%EM!w$4m!w$0N!w$~!w$:!%iB%!w$P?@!w$w?9!w$'O!#kJ'7O9!'U76!s$'i2Z4HDT!'e/$Zi2[3HDT!s3$[!s9%!s2Ai2\3Hms!s3$\!s+$Wi2]4__rc!s4$]!ul$\i2^4Hinv!s4$^!,La$n211100001012!s/$0!&hj$Wi2_3Hf!#GM$_!sSE`2H!2va$`!sRC!s+$!1+/%n20!sL-123000i2a1e!u-$ai2b4Hsok!s4$bi2c3Hfb!s3$ci2d3Hv!s3%di2e5Hpin!uy%ei2f4Hsc!x8%fi2g4Hsc!v{%gi2h2C!/wQ$h!0A]+f0O6i2i1E!tk$if0O1Q6GQ53Q6DQ6!1Wd9!0DV-!0DJF2JQ!0COFf0Q6DQ!//4%CQ1!0FJJ!2%4G3!2%4G!0F2I!2%4`!s-$4SEP!0F236Lf9Q6C!0Ek:CO5!-v@&!-tS,9~O3SEQQ!0@w+!-s&&!-s<'!-sN+!-s`'!-sr'!-t+'!-t>'!-tP'!-tb'!-tt'!-u-'!0<V:CO1SERO4SES!t\'XQ2[Q7IQ7JQ7JO4SET!s@'|Q6}!02<&Q5a!-nv01Q!0n}/EUO3SEV!0>[$EW!tM,!sf-4CQ6vQ5cO1SEXO4SEY!tR06Y!0=r&!'Y^$EZ!0?x,E[Q!09y+E\O3SE]O3SE^O3SE_O3SE`O3SEaO3SEbO3SEcO3SEdO3SEeO3SEfO3SEgO3SEhO3SEiO3SEjO3SEkO3SE!$pdZ!/O%%!/CD+[O!/O-i:0Q!-ud%!06\'Em!-}P49~!06\$SEn!z9&EQQ6{QEkfK!sp&!sm&zO2QEm!-}U29~!06_$SEo!sf,74QEj!v0N7{Q!0-]5=O!/J$U3Q!&#x$:0!0,s-9~!-10$Ep!'l=$Eq!$$D$3SQE!/p5$SEr!s]&!0,s89~!0,s$SEs!u^-8QEiQ!0,qH?!#5O%!0%:,;Q8>Q8BQ!0%{58FQ8JQ!/zYI!/fWN!t_,\O!/YH~!/YHB7jQ:r!'gm$Et!/tW-!/2O8:r!/tC'pB!/2O69~!/t=$SEu!wf-9QEh!}PZ!/fe&!-VX/!-PXb!/0%-9~!/qp$!}L:79!uD$v!uD-<QEg!/qsI>!z+&!/ne,yQ8zQ!/on88~Q91Q!/m]~!#5-1!z+~!z+8Et!/m]D:r!/m]A9~!/m]$SEw!w[-=QEf!yyb!-WS/X!yyr;!yy>=!uD$x!uD-?QEe!/mc=!0;f%p,1SQ93Q94Q!/kp297Q99Q!/j7m9>Q!/g--l!y^~!y^I[!y^F>O2SEy!yaA?!wC$z!wC-@QEd!#?-`!wk$\O!/g1l9~!uC&{!y[<@!u>$|!u>-BQEcfL!sk1A!#>|:7B!sf$}!sf-DQEb!z#/!%Z}N9IQ!/b-0>!#?+V!/b-8E{!-6o$!#>|&!#>q$E{!/b-99~!/b-$SE~!uS-EQEa!uS/!/a/I!/wm%!s@,9MQ9NQ!/_,79QQ9SQ!/]0m9WQ!/Zd3XO!/Zd~!/ZdPEy!/ZdAEt!}BAEO4eSF0!wm-FQE`!/Zg+:0Q:0!z{7F!s_$1!s_,ESQE_!/Zj6CQ6C!/Zj+!#R\$!t&$6C!/Zj~!/ZjKCO2SF2Q5yQF2!#\YA!u/+Q6C!/ZjgCQ!/ZL'C!/ZL3!tg$3Q3n!sN'SF!'Qn%!s<,aO2SF5!/Z6$F3QF4!s+$5Q8L!s/$3!/Z6%F3O2!/Z6C!tS$!#~_$6CO2!/Z3%!/WZA9eQ9gQ9hQ!/VC~!/VCG!x+-!sS?F2Q4gQ!/V0I!w/,!/Uu~!/UuHEy!+:4%!/Uu+SF6!#<t6ER!#CTAES!/Q%+EQQETQE^g03UE!y2$[g03V3!s1,hO3!'tZ$3[!#:s&JO2SF7QF7!t'7T!t'1WQE]!~=N!$U%A!+An8!%[/WiQ!/-s'28O!yTI!0^{%6O2Q7rQ<h!y\,!+A~&!tYW!+Jq$66!t,&EUO2O3SF8!$W1M!-am$!so25a!so%9!tu+!+CjBQ!$WI'!1Bf&54O2SF:!1b5056QF!-ty$!sS+3\!u-$SF;Q;j!sL%;qQ5b!#a^$!#b,'!#k[&fU!#<5/!#X3QEm!t;$!#?w2m!uh%!#?w6EW!zT1YQE\!#:L0bQ4CQ5cQ5c!/yc'5cQ!#:L'5c!#:L~!#:LJ5cO2SF<Q5yQF<!#:LH!uI$!#:Lf5cQ8A!#:L$!s1$!0D70!tg$=Q3n!sN'SF!2QP%!s<,HO2SF?!#:L%=QF>!s+$?Q8L!s/$=!#:L&=!#:LD!uL$!#:L%5cO!09V0!#D-k!#:L}<!#:LH<Q4g!+]2-!#:L?!w/'!+L\$!#:L~!#:LC!#]}%!#eY&!}O%!#PLAEX!#:VBY!}{1!#iP'!}Gz!/h]V67!0zT1!}UB!-Ks&3\!/hWx9~QEZ!#XY<E[O4eQ!/gd$EQO2SF@!/ggDO6!/d]/9~!#nL&wQElO3O4SFAeQFAQ!/g_4:rO3SF!#q6&E[!s/'!#o7&!#og'!#p['ESQ!/f++O3SFC!/f-3:rQFCO4SFDeQFDQ!/f%1f!&Y#$FE!/f%7f!&Y#$FF!&Y#2FG!sQ6>O2SFH!/f%$FI!-~7$FJ!/f%$dQ9wQFGQFJp+03c!s4$IQ4Tf9!/f%5FE!$I@%;8Q6uO!/eE1!t\$!sD&!/ec4FH!sD-2O!/eQ1FKeQFKeQ:4Q;8!u,%:7O3SFLeSFMQF!/V\$<Q!/^q-!-iIZQ:UQ:XQ!-g,c!/XGiQ:[Q:_!+~m~!+~m;Q:bQ:eQ!-|$c!/QD~01RO!/=g~!/=g;gQ!/N55!tZb!/N5rQ!-zb~!-zb:Q:jQ:lQ!-xAc!/Kfi!/D4'!#rZ/\O!/D4~!/D4B!/GV/\O!/GV~!/GVc[O!/GV~!/GVO[O!/GV|Q:qQ;;!/G>$FNO2Q3nQFN!/Es9;;!/G>$F!2$a%FO!sO>sO2SFP!sO&P!/G>9;;!/G>$FQ!sO&Q!sx=76O2SFR!sO&RQ:!sx;7:O2SF!2%K%FSQ!/G>8FTeQFTeQ:zQ;;Q;4O2SFUeSFVQFUQ;6Q!/Dv'h!$g$,!/Ds$FWeSFXQFWQ9w!/>e/@6Q;=O4SF!/?#3@6Q;?O4SFZ!s@7AO4SF[!s@6!/?['EV!/DQ$F\O4SF]!sk7DO4SF^!s@7IO4SF_!s@7MO4SF`!s@7PO4SFa!s@7TO4SFb!s@7XO4SFc!s@7!u1$d!#BB%eO2SFfO2SFgO2SFhO2SFiO2SFjO2SFkO2SFlO2SFm!/AX$;eQ!/ABZ!&=%$!&kR02O3SF!+t\_SF!%z0Z;pQ!/<R2!t]$p!t]_O!/2E3@6!$2H$Fq!$2H$F!}k$!32s&Fq!/<R,FtO!/&T$@6!/<M/;!,3a0@6Q!/<+&!s1%!+u>3FYeSFuQ9wQFZQFm!x#$}Q!/;cZQ<0Q!/9W6!/]l~!/]l;Q<3Q!/7H6!/[8d!w~56uO2SFv!/7E0Fv!/7E3@6!/7E/!/771@6Q!/7%&!s1%!wu5ZeSFw!wu$[QFl!#ws,!/6ev!/w2~!/w2;Q<<Q!/4V1!/shd!/4S?@6!$#O$Fx!/4S0Fx!/4S3@6!/4S/!/4E1@6Q!/47&!s1%!x-5[eSFy!x-$]QFkQ!/F-+bO2SFzQ3[QF;!~B&{!v_Z!#ck_!#^Z%9!#c`BFz!#Xpa!uR~!uR;!#l=$!#`Y'!uR={!uRa!#3%8!$FJ'F|!#jC%!y~'|!#ji$!y~1EVO!/;S4F\O3!z13!,-V'F\O3SF}!z?+F}!z?6]e!z<$^QFjQ9wQ<CQ!/:H[<LQ!/79/2O2SF~!vW_Q!/79'<RQ!/4`i!''_$Q!#>z`!tI[WQ<XQ!#>f`!,>5%!%Cs$L!%Cs5!,LU8Fq!-vr$G0O2QF!3}v%!-yg:G0O1Q!-yR=@6!-yR/!-yD1@6Q!-y6&!s1%!z45^!z4%_QFi!xR$vQ!-x'[<~Q=2Q!y~fwQ<yQ!-r5l!'/2%!y~~!y~=!'-g$!y~h!-mh$L!%GP%!y~H;GO2SG!3Po%G!-^z&Q!-f1=G1O1Q!-ey=@6!-ey/!-ek1@6Q!-e]&!s1%!z-5_!z-%`QFhQ9wQ=HQ!-dR[=PQ=S!z-f!-a0$!-^\l!',^%!z-~!z->XQ=Y!z-j\!z-+c!z-KKO2SG!#<-%G1!z--!-RX:G2O1Q!-RH=@6!-RH/!-R:1@6Q!-R+&!s1%!z-5`!z-%aQFg!xZ$iQ!-Py[=qQ=t!z-gjQ=lQ!-K'l!'+2%!z-~!z->yQ=z!z-j}!z-'!-?#HFq!-</$G!&@L%G2!z-/!-?#9G3O1Q!->o=@6!->o/!->a1@6Q!->S&!s1%!z-5a!z-%bQFfQ9wQ>;Q!-=H[>CQ>F!z-f!-9~$!-7Rl!'&^%!z-~!z-=!'&;$!z-h!-3,$L!%S%%!#56HRO2SG4!z-&3!z--!-'N:G4O1Q!-'>=@6!-'>/!-'01@6Q!-&z&!s1%!z-5b!z-%cQF!s/$>\Q!-%o[>dQ>g!z-g]Q>_Q!,{yl!'%2%!z-~!z->lQ>m!z-jp!z-+w!z-KVO2SG5!z-&4!z-/!,ou9G5O1Q!,oe=@6!,oe/>!#bt3!,oI&!s1%!z-5c!z-%d!#s,%>|Q!,nQ[?2Q?3!z-g}Q?0Q!,i_7!#h#[!&}s$!xfh!,fl$L!%XY%!xf<!#gu$G5!xS/!,_59FrO1Q!,^}=@6!,^}/!,^o1@6Q!,^a&!s1%!xS5d!,^a4SG6!#uE'!,^a-@6Q!,]]%!,^V<F\Q!,]b&O3SG7O4SG8eQG8Q!,]_+!,@#%!,]1g!s/0!,]$&!s$3SG9Q!,[o,!,\p0!,\e0!,\Z0!,\O6ERO2!s<6XO2Q!,\X-O3SG:!,BG%G7p!,:1$!,\Z;Q?VQ!,\M9!,\@4!,\8'!,\0'!,\$'!,[x'!,[p4!,[h=!,[Q'ER!s/'!t$'EXQ?e!vp5!s$1SG;Q!,V+$!,L2FEVQ!,K>&!0{C$!,Js-!%'G$4Q?oO3!,Ji%!,H%A!%'d'O!,H-%EX!,Ha4?sQERO4Q?!$;H$9SG<QFCQ4IQ!,Gz3!s@$O4SG=!%Yz$?wQ!,Gu1G9QG:Q!,Gp-?{QG7O5!%+O'8QG=!,Gb$Q!,Cs<!,4d+k!%cn-G>Q@7QG<O1SG?!,Ci7Q@9Q@:QG?O2!,CU&G@!$:r%!,@`'m!%3H$SGA!,-n>G>QG<!,,L53k!'}41GB!'rZ'!,<#&G>Q@>!tw&C!+|+&G>!#33&A!sA&DO!,C>H@HQ!uf0G@Q!,=pC!u2-!,=p8!tg,!,=p'!t_:!%8YIn!v63E!2X$$G!+#f$!%8_/nO2SG!%:>$!,B]LCO1SGHO3SG!%;>$!+$`B0f1O2SGJO!%8{8SG!%;^H!zP2n!zP0L!w`4!z'+GJO3SGM!yz@L!wn/GE!y_5L!wn-GL!wn;!to&@MQG?!,BM,!t\+!v1+1!{a'N!yU@M!{a:o!xQ3O!u$+!,BS'M!yp/M!u$9!yhI4!4/|1SGP!yh&!xh%!++T/!x?$RQ!yhD!yRJ4!yR%S!yR<T!yRH@5Q@QQG?!,BI,!y9,NQGSO3SGU!wR?!%rM$2!z30V!yL0P!wJ+!,BC&GV!yL/V!wJ;!t]2PQ@TO3SGW!t]E3!t]0X!yD943!x,3Y!tx+!,B7&GX!tx/X!tx7!yBJ!43`1SGZ!yB&[!yB56O2SG\!yBl!43i>SG]!y?H!wP0!,B7&7!}d'^!wYE6!wY0_!y80!,7P+!,B7&G_!w>/_!w>9!~s2!xU;7!w@3`!t=+!,B#'!xU/@!xU6!xS?@e!x8&a!x85:O2SGb!x8l!46C>SGc!x8H!vR0d!#<v/!,:g+!,AZ0:!x&0d!wa/d!vJ7!st%!,2Z+=Q@[Q!,/Y'SGe!,=A2!sQ/!tG/;!tG0f!,=A,Gf!tG&!,=A4!,7m,!,<~$!,4m+1!,:$&SGgQGeQ@fQ!,8sB>!+5]9!,8p5A0!&6X8>!+K3C>!,40C>!,40C>!,40C>!,=36!,7x/SGh!ux5=!ux:!,7x:v!&<^8=!+NSC=!vFD=!vFD=!vFD=!vFD=!vF5SGip!,M?$SQ!,7KnA!}H$!,3w,@sQ!,0U'A2!+H{+1!+H{$SGj!+<]OA3QA3!+<]&Gk!+TUaA=!u/&uQA?f0Q!,+S-@}Q!,%1'A?!u/,>!u/'l!u/Q@QA@!u/+m!u/cJ!u/%=GQALf0Q!+|a-A:Q!+y?+L!u/,K!u/'n!u/QMQAM!u/+o!u/cW!u/&hQAYf0Q!+tG-AGQ!+p}+Y!u/,X!u/'p!u/QZQAZ!u/+q!u/c!57e$Q>:QAff0Q!+k`-ATQ!+h>+f!u/,e!u/'r!u/QgQAg!u/+s!u/bB!z4%!&-O$f0Q!+bT-AaQAb!%m7'CSGt!+FzPCQBC!tw+u!+^r~!+^r2E!+^rCE!#7ECE!#7ECE!#7ECE!#7ECE!+^f-G!,>-$!+^f8E!+L9&GwO2SGxf0Q!+[g-AnQ!+XE'Gx!y|+Gw!y|'y!+XHRGvQ>~QGxO3SGzQGz!x9+{Q!+XFHH!%h[5SG|!#De4HO2SG}!#DekJ!#De?~!w5&!s$-!#De0!+XIBG!uM2AtO3SH0!uM5GO2SH1!uM,!+Wu$!+W]$!+WH$!+W%-A{QGH!#QM$!+V_$!+VH4!+V?'I!uX?H2!uX;!|J&DoQ>^QDnO3SH!#>R9F!z''H4O2SH5O3SH6Q!+S>'Ar!#AM'HQ21QH6!#>w&H7!uH$!z$NH6QH6!yr'H8!v_%QH6!tU$O2SH9!s9$5QH6!+S%'H!vn$!+Rc$!+RK$!+R3$!+Qi-BR!vn$SH;!s@$U!s+$!+Q,3BXQ!+^b2SH<!+Ps/H6O3SH=O2SH>O2SH?O2SH@O2SHAO2SHBO2SHCO2SHDO2SHEO2SH!u-$G!+Ps&H8QHG!+Ps$H9QHFQ!+Ps'H6!$EA%DR!+Ps-H6!$>X%DWO5SHH!s@0!$7j$D]O5SHI!s@1h!s@$cO5SHJ!s@0!$&6$DiO5SHK!s@1[!s@$mO5SHL!s=,!#tW$H4O5SHMO2SHNO2SHOO2SHPO2SHQO2!&oV%H3!u9+Q9FQH5!s>&Do!s>,>[QD!'mN&Dk!s>-:QD!&pF&De!s>,=hQDd!s>'_!s>-GQD^!s>'Y!s>,<uQDXQ!+Pi4DRQ!+MvnOO3SHR!#v{^SHS!t][!+Mv4!t]$T!t]_QBueSHUO8QHSQHU!$6+Z4Q=5Q!v7c!'$#,!+MWa!v2cyeSHW!#<8%DXO2SHX!#<;%DWO2SHYO6SH!'|n,C0QC1QHXQHYO6O=!vjaUQ=V!vjd[!tk-!+Hg`!vjbC4eSH\!vj'^O2SH]!vj']O2SH^O6SH!#EI,C:QC;QH]QH^!vjevQ=w!vjd!&z:,!+Cwa!vjc>eSHa!vj'dO2SHb!vj'cO2SHcO6SHd!t}-DQCEQHbQHc!vjd!$;c$!vjce!tk-!+?/`!vjcHeSHf!vj'jO2SHg!vj'iO2SHhO6SHi!t}-NQCOQHgQHh!vjeiQ>j!vjdj!tk-!+:?`!vjcReSHk!vj'nO2SHl!vj'mO2SHmO6SHn!t}-XQCYQHlQHm!vjd!+5c$!vjco!tk-!+5O`!vjc\eSHp!vj&H5O2SHq!vj&!#HW$rO6SH!&|=,CbQCcQHqQHr!'3S&HHQHQ!#B{,!#:X%!#B{3!s>'!#B{2!s>+!#B{1!s>'!#B{2!s>+!#B{$pQDY!+0s+DWQCdQHVQHWO8!s-%QH[Q!#8A/fQCg!#8A-!sK%`Q!#4z/iQCj!#4z-!sK%eQ!}[0lQCm!}[/!sK%jQ!z<0oQCp!z</!sK%oQ!vu0rQCs!vu2IQHP!vu,!#HT&!vu3!s>+!vu2!s>,!vu1!s>+!vu&pQD_!'oc+D]QCt!vO$\O8!s-%!v84vQCw!v8/!sK%!v82yQCz!v8/!sK%!v82|QC}!v8/!sK%!v81D0QD1!v82JQHO!v8-!#KL%!v84!s>'!v83!s>+!v8%p!v5$h!s>,D2!uj$aO8!s-%!uS3D4QD5!uS/!sK%!uS1D7QD8!uS/!sK%!uS2:QD;!uS2KQHN!uS,!#M_&!uS3!s>+!uS&pQDk!'Jf+DiQD<!u,$fO8!s-%!tn4>QD?!tn/!sK%!tn2AQDB!tn2LQHM!tn-!#O5%!tn'p!tk$[!s>,DC!tH$kO8!s-%!t14EQDF!t1-BpQH3!'7]+H4QDG!sZ$p!'4j1H9eSHt!ta$:QHEQDHQH3!'4h+H5QDHQDo!'4h+Dn!s8$k!'4h+Dj!s8$e!'4h+Dd!s8$_!'4h+D^!s8$Y!'4h+DX!'4h5DSf!#;g,!'4--i!'4-<DSO2SHu!#:[&RO2SHvO6QHS!sq-LQHUQHuQHvO6SHw!&{l4!'3SLI!'3S+Hx!'3SE!&{H8H!sl-y!t=+!&zI$i!'3H8!#Kr%QHVQHZ!u86!'3%<HxO3SHz!#e&8I!'3%+H{!'3%[H!sl-|!tK1yO3SH}!&}0'!ue9!'2~6!#9T%!#9q$!ug6!'2_3!uY%H{O3SH~!#gF8I!'2_+I0!'2_[H!sl-1!tH$}!tH$|O3SI2!'#y'H|Q!uoC!'2\9!#8h%!#9,$!uq6!'2=3!uf%I0O3SI!#io9I!'2=+I4!'2=[H!sl-5Q@\Q!uf$QI1O3SI6!'&z'I1Q!v#R!'2::!#8q%!#96$!v%6!'1s3!uv%I4O3SI7!#lP8I!'1s+I8!'1s[H!sl-9!tH$6!tH$5O3SI:!'-3'I5Q!v7`!'1p<!#9o%!#:4$!v96!'1Q3!v-%I8!#o>:I!'1QdH!si+!t?$:!t?$9!t?$!uw&9Q!v;m!'1H?!#;V%!#;s$O9SI;Q!'1K$HDQ!'1F7F!$1@-I<QDrQG;!'1A4QDsQ!'1%&DupB!'0G,HC!'0G2!sm,!'0G+QDvQ!'05&!'/d1H!3zj$!'-`&F!'/d$!'/N$DQBNQDzO6SI!'W#$QQHA!sU3FO2Q!'-o$CQBPQD|O6SI>Q9wQH;QH@!'-X2!tm,!'-X&GHQ!'-Q'GHO2SI?O6QH!&6^$=QGHQ!'+r,GH!$0m&QI?!'-Q6H?!'-Q2!t@,!'-Q&E0QE1QE2O6QE3Q!'+W1H!&Hx$=QDQQ!'+?$AQBVQ!''}&H<QH=QE7!'&5/!#A2$H5!s;0!#B1$Dn!s;1k!#@Q%!s;0e!#@T%!s;0_!#@W%!s;0Y!#@Z%!''F7DSQE9QHSQHwQ!''14HuO1Q!'&z-E<QE=!#@3&O7O9!#>$$!'#j5HXO1Q!'#[-E?QE@!#cS'!sa$[QH_!&|K5H]O1Q!&|<-EBQEC!#O/'!sa$`QHd!&y+5HbO1Q!&xu-EEQEF!#L3'!sa$eQHi!&ue5HgO1Q!&uV-EHQEI!#It'!sa$jQHn!&rF5HlO1Q!&r7-EKQEL!#HB'!sa$oQHs!&o#5HqO1Q!&np-ENQEO!#GM'!&k`%SI@!$b=0!s$,!zG$!&kHA!s24!&kM%!s+$!&kE%!s+$^!&j<G_!sLH!&k0c!tl$a!s+$!&jt%!s+$d!s+$!&kI$!4tC$g!s+$!&jN1!t+$!&jI%FQ!&=H%EQ!&fN;E!&fN:E!&fN'!&f=~!&f=J7NO4SIA!tT'XQ4k!&f5%!3{X52Q5H!':m,1O1SIBO4SIC!sf06YQ7N!t$&D!&e7,IEO3SIFO3SIGO3SIHO3SIIO3SIJO3SIKO3SILO3SIMO3SINO3SIOO3SIPO3SIQO3SIRO3SISQ!&bu1IRQ!&bG1IQQ!&_y1IPQ!&[K1IOQ!&Y?1INQ!&Tt1IMQ!&Rh1ILQ!&N]1IKQ!&LW1IJQ!&L%1IIQ!&If1IHQ!&E11IGQ!&Db-IAQIF!&Db6E!yr$!z@,!&Db+E!&1<~!&1<D9nQ5yQ9n!&11H!u>$!&DWgE!&DW+E!&DW3EO2SITQ3n!sN'SIU!$Pq$!s<,aO2SIV!&11$ITQIU!s+$VQ8L!s/$T!&11%ITO2!&DWCEQ6E!&DW&!tJ$W!&DZ~!&DZv!x/-!x\B!&DZL!w2,!&DZ~!&DZ0!&D-8!2n%%!#YK$!&0V6IA!&0V/ICQIEQ!2rs$F7Q!&,K$I!+s<$!sa4C!sa1!#5R'QIW!tZ&!&DR%NO2SIXQIX!&PM5IDO4eQ!&-%D!&,};ISO3O4SIYeQIY!&,}%!&,l'I!#8e&!#7Z'IA!&,Z'SIZ!&,V6IZO4SI[eQI[Q!&&D$!%m'$!%la'!%lM$!%l9$F[QFkO2SI\O2Q!%d/'I\Q!%_D+kQFyQ!$zn&!$zl2?HO4SI]eQI]!$z=y4kQ!/X+4SI^Q!$z,k7N!$yo1SI_!/WI/!$ym~!$ymi7N!s/,!/R~CI`!$yb+?mQ!/D`'!$x=17N!$x=&9SIaQIZ!$x;7!s@$O4SIb!$x;:I^QI_Q!/@f/Ib!$x&G!$wo$IaO1SIc!$wo>IcO!$wo'IdQ!$wXCIa!$c|+!$w=:!tE%e!$w=6!sA%fO!$w=K!u40Id!$w=D!to-!$w=8!tg,!$w='!t_:!$db8!$vl-!$v`SEO1SIgO3SIhQ!$utRGL!v+4!$uSC!wu/!$uS7!wm-L!v+;!wT'MQIc!$uS,IdQ!$u<C!tN/!$ty7!wT-M!tN9!wL:!$tP,!$tDFIhQ!$sXOIc!$sX,IdQ!$sJ@GV!u`0!$s77!w0-V!u`;!t<+!$s%?GX!t<0!$rS7!t<-X!t<7!vt:!$r&,!$qvFIhQ!$q5LIdQ!$pv@G_!uN0!$pc7!uN-_!uN9!$pc3!sz/!$pH7!zB-!vJ6!vH:!$p:,!$p-FIhQ!$oEX!#4~-!$oE4Gd!v0/d!u46!$m>-GhQ!$g,,GjQGkQGlQGmQGnQGoQGpQGqQGrQGsQGtQGuQGyQ!$Us:!$UM-!$UAFIhQ!$TXS!$T2-!$S~OIgO3Q!$S==!$RY$!$R9$!$QX$!$QK$!$Q=I!#7i$iQH@O2SIjO2SIkO2SIlO2SImO2SInO2SIoO2SIp!$PC,Ip!$PC'IoQ!#}3'InQ!#i6'Im!#i62!#e'$I`!#h{OIl!#h{8I`!#h{IIkQ!#hX'IjQ!#h5$!ui$!#h58I`!#h5+Ig!#h5+IgO2SIqO6QIi!#fl%Ig!#h5-Ig!#h5+q!#h5NI`!#h5C!#a5~!#a5~!#a5~!#a5J!/]%'102!t3$!s'$!tR%!sF=i2j3A0!x/%ji2k3A0!'N/$ki2l3P2'!s3$l!vg%i2m2CM!s2$!#SW$hi2n2C!u9%!%SM$ni2o3C5!sw%oi2p3C7!&Hs$pi2q3C6!x8%qi2r3U2!s@%ri2s3U2!tF%si2t3U2!sz%ti2u3U1!#T?$ui2v3U1!'O\$vi2w2U!s?%wi2x2U!s>%xi2y2U!sq%yi2z4HIM!&hw$zi2{2UO!s2${i2|4UPB!sN%|i2}4UST!sh%}i2~3US!s3%~i303FRIpB2130i313Pz!wT$31i323Pz!x#$32i333Pi!uy$33i345Pstr!vB$34i352PS!s2$5i363MO!s?%6i371T!s1$7i383MZ!s>%8!s9'93_H9pB0139i3:3HGR!s3$:i3;3_H8!s3$;!yo7!z=/i3<3_H7!sS$<!sSE=3_H!yk$3=!sSE>3_H5!sS$>!sSC!sF+0!ss;?3_H4!ss$?!sSE@3_H3!sS$@!sSEA3_H2!sS$A!sSEB3_H1!sS$B!uwEC3_H!s3$3C!sSED2_H!sR$D!sR?!|v$3E3Hf!}'$3Ei3F3HIN!s`$Fi3G4HOUT!s4$G!uDEH5H!zG%013H!tqEI3HPB!sS$I!sSEJ3HHD!sS$J!sSEK3HPV!sS$K!sSEL2HW!sR$L!sREM2HS!sR$M!sREN3Hsp!sS$N!sS=i3O2RF!wB$Oi3P2Ch!s2$Pi3Q2Cp!s2$Qi3R2Cw!s2$Ri3S3Hol!s}$Si3T3Hao!s3$T!weEU4Eout!sT$U!sTEV3Ein!sS$V!ubEW2Lh!sR$W!sREX2L!v5%X!sREY2Lw!sR$Y!{+EZ2HC!sR$Z!s+$@i3[2MF!s2$[!t8C!sL$A!sLH!}_F\3HR!tY%\!sSC!wNC!sl$C!sLHD!xBE]2Zs!sR$]!sxHP!v/HQ!sLHR!x/C!v{%i3^2MP!s2$^!w/E_2M!}E%_!tRH!#65E`3Hpb!sS$`!syHD!syEa3Har!sS$a!sSEb3Hsc!sS$b!sS'1!{X<c4El!4I{$3ci3d3Eh!s3%d!xxEe3Ew!sS%e!sS=i3f3HS!#;@$fi3g3HR!|j%g!t/Eh2H!#8&$h!u>+0!u>;i3HD!#A'$ii3j2P!#;X$ji3k2P!#<9$ki3l3P1!s?%li3m3P1!t9$3mi3n3Hs!#5,$ni3o4reg!uP%oo").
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
  ltac2:(KReplay.run1z (kr_t_Defl6u_1 ()) [] "#3iVp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>g006?S1?g00M2S1@g004eS1Ap,2dsO1g008=S1BQ11!t''1!s%$!t1&CO1S1DO1S1E!s7%FO3Q1?Q1=g006YS1Gf1g007ZS1HQ15Q1B!sj$!u<$IO1S1Jg008[S1Kg0097S1L!sL$JO2dO3O2g009ZS1Mg00:^S1Np,1p!t6%O!t6'Q1Gf2Q!t+,1!t+&PO1S1QQ1KQ!sz&Q!sz&Q1Mp,5flushO1!sl/3Q!tr0!uX&R!si-R!si$S1S!sl&2sp!si14!si-3O1!sa-!s7%!sf&TO2p,2raO3g00;dp,3ROMp,3memp,1Sp,1pp,2zp!wK$!t{'!sX$!tB$g00=2S1Ug00>AS1Vp,2HHO<g00?QS1W!suC2spQ1UQ1V!sI'!s+%2dsO<S1Xf0Q1Xg00@ZS1Yg00A5g00B6S1Z!v8'2!xy-!z;51!s/1!yB,[O1S1\O1!s$'S1]!s,%^O1S1_!s?,!s<%`!t=71Q!sO5a!tf:1Q1^!sR1O1S1bg00CB!v6=O6S1c!v[1g00DKS1dg00DhS1e!|&&!tE$!|r$fO2S1g!vg/;S1hQ!v]$FG!wVXg00GPS1i!}>,HjS1j!s5,JBS1k!s5,KZS1l!s5&O?S1mQ1Y!zV$@g00MPS1n!u++!s0'O3S1o!sM/NjS!th$!sM%p!sM-q!sJ%Q!ur-e!sE-rO2S1sO2S1tO2S1ug00PGS1vQ1>!s%$v!~n%PaS1wQ!#4d%8!wU%xO1S1ypB1000S1zQ1z!vU%QCS1{Q1Zg00RFS1|p,2fxf:!|n$<!x_-1!y0-1!s57D!xi,}!x|3!s=%~Q1KO3S20!w@+SGS21O5Q!tE'1!tE4!tB8!t-922!t-&3f0Q21O5S24O3!w>$!}aMf0f0!}Y'25!vA%TRS26f0f:O2!s7%UdS27f0!{u4!s%5;!tj'8!t{39O1S2:!|`=!s+%]O!u`8;O3S2<!yi'=Q1G!vY&!#5W$8O1S2=!v+&>!#6B%1S!yZ$2?!s]9R!sU&@!sU$g00VlS2A!v8&B!u@$S2BO2S2CO1S2DO3S2E!sq9J!sq&FO2Q1OO3S2G!sO9Q!sO&H!#8{3S2I!uT<\O1!s^&JO2S2KQ1MQ!#<6'!sc%L!sc<2Q1[O1S2MO1S2N!sn&O!tN$Q2Ag00WIS2PQ1RQ!uc%QQ1RO2O1S2RO3S2S!t#<3!td+!#9k+S2U!sV$6Q15O1S2VQ1?g00WfS2Wg00XFS2Xf0g00YMS2YQ2VQ2@Q!s/&>!s/'O!s/'J!s/&!tB,D!tB&!s?41Q1!wl$Z!sG&g00YmS2[Q2VO1O3!s$,S2\O2g00ZMS2]O3S2^!#==,f1O2S2_Q1Gf<f1O2O3!#3E$i201rpB1120g00ZmS2`Q2Yg00\4S2aQ1@Q1@O2S2bg00\TS2c!s9%Q2CQ2BO4Q2[Q2bO1S2dO3S2e!}L%f0O3S2fO2!s$9i211MpB0121O2i221R!s3$2O2f0Q1hQ1u!w0$mQ1tQ!#5f/!#5@%Q1{Q1Z!#3o'>Q!#44&Q21O5Q!#30&!~Q$Q!~L$!|F$YQ!|u%!|D%!{W%!{4%!z_%!z$%!y,%!x[%2VQ!vc+!vZ%@!vZ/!vU%Q!u_=!uZ'!uU/!uL%YQ1oQ1s!uUGB!uUEB!uUkD!uUd!uL%YQ1qQ1r!uUGF!uUEF!uUkH!uUdqQ1rg00]4!u9$`Q1aQ1bQ!#A22Q!#@f/f=O<!#9b$^9!s]/!#:`3dsO8S2g!sR%_DQ1Z!sI/2dsO4S2!#AX%`NS2!#@v&!s8%ae!sW/p!sW+j!v&$`!ts-3memO3S2k!s_%bnS2l!t8,g00d2O3S2m!s_$l!#=w'e:S2n!#Jk$Q1gO3S2o!#@1$fGS2p!w/$y!~^+1g00f`S2qQ1xO1S2rO3O1Q!sM21O1Q!s@%S2s!#4>&31x!wa$3S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2z!y,&gQ2z!z$GK!z$EK!z$kM!z$c!uL&YQ2hQ2y!uUGO!uUEO!uUkQ!uUd!uL%YQ!{',2x!u\GS!u\ES!u\kU!u\d!uS0YQ2jQ2w!u\GW!u\EW!u\kY!u\d!uL%YQ2kQ2v!uUG[!uUE[!uUk]!uUd!uL%YQ2mQ2u!uUG_!uUE_!uUka!uUd!uL%YQ2oQ2!#BNGc!uUEc!uUke!uUdoQ2tfVQ1m!#;3$gBS2{!#;o'g00hES2|!#:t&!#Ir$g00iMS2}g00ilS2~!s8$jKS30Q1@Q!#V]'O2S31g00k]S32!s@43O7S34!uL$!t>0loS35!t>'RQ2}!s%$~O1O1S36Q!t2&j!sp-7Q!t,&!s;/8O7S39!t,5n5S3:!t,,!sx,k!sc-;!sx'!s;/<O7S3=!vD%o;!sz+Q!#aw&!#Si%1SQ!#Y&+6S3>!sX$10F!#?d,2zp!sK-4S3?!sK%1O!sH93S3@!sH%2c!#[?W!sr-<S3Ag014!#UP$!wZ,!v],!um,!s]-5S3BO2S3CO2S3DO2S3EO2S3FO2S3GO2S3H!|%Gh!|%Eh!|%kj!|%c34Q3HQ1YQ39Q3G!uUGl!uUEl!uUkn!uUd!uL%YQ3=Q3F!uUGp!uUEp!uUkr!uUd!uL%YQ3>Q3E!uUGt!uUEt!uUkv!uUd!uL%YQ3?Q3D!uUGx!uUEx!uUkz!uUd!uL%YQ3@Q3C!uUG|!uUE|!uUk~!uUd!uL%YQ3AQ3B!uUFp+01A!uXD!sL$!u[jp+01C!u^dA!#:U$5:S3I!u2%O1Q1Y!#:c-!s7$Q2`g016I!#:p?!#:,,8!#:|-O3S3J!sk$!#T;%Q!#fK'UO2Q1UO3S3KQ2tO2S3LO2S3MO2S3N!wAME!wAHE!wAnG!wA`!s]%f0Q!w<-3N!w?53M!uzMI!uzHI!uznK!uzh!ui51YQ3JQ3L!urMM!urHM!urnO!xnj!u^$1YQ!{f$!ugMQ!ugHQ!ugnS!ugj!u^&f0!uc$!#y~%Q31Q1dQ1R!#zG,2S3OO3S3P!sL-7!#zg/3Q!sA-;!#z[/3R!sA%g017Sg018a!#4K,1S3SQ3SO3S3T!sh+g01::S3Ug01:WS3Vg01;7S3W!sA%;W!sf/O2S3XO1S3Yg01=2!t%1ZO2S3[Q3[O3S3\!#6^$>OS3]g01>kS3^Q!sI%_Q3]Q3YQ3YO2S3`O2S3aO2S3bO2S3cO2S3dO2S3e!y$JV!y$HV!y$nX!#9tcPQ3eQ1YQ3QQ3d!u^JZ!u^HZ!u^n\!u^d!uU%YQ3RQ3c!u^J^!u^H^!u^n`!u^d!uU%YQ3TQ3b!u^Jb!u^Hb!u^nd!u^d!uU%YQ3\Q3a!u^Jf!u^Hf!u^nh!u^d!uU%YQ3_Q3`!u^Jj!u^Hj!u^nl!u^d_Q3`g01?IS3f!#:+&@!#]/-Q!#_I2!#^3&f0Q33O7i241z!sx$4frQ3OfEO6!sfHQ3O!sg$Q!tG&7!tG3!#_R-36f0Q38O7!t8&o!#;T+fB!t?2!s^1!sO,!sf$!t<';!t<4:!t<3<!t<+l!#<O+f?!t<3!#`A0!$8_+3<O7g01?e!$@=R!#^b&2HHO!y;$1YQ3]Q1U!$Aw$2Q3]!sN%!$/G$!$,?%1Q2Z!#<t$gO1S3hO2S3iO2S3jO2S3k!sn,3^p,1SO2S3l!s5$U!#aO$!$4o@P!$4o73mO2Q!t4%nO2S3!$;d$Yg01A8S3pQ3^!xl+!u,$Q3U!x},3O!sc&O2S3q!tn/!x0+!s[+!xA+!s[0r!s[1:!s[3!w`+!#B=$!#AZ'2!sj-s!sj0!#{k&!t|,!#{|,!s[,t!s[0!$H5'2S3u!s^&!s:'!vv-EO1S3vO1S3wO1S3xO2S3y!v\&zO2S3{!s|/g01ATS3|!y?$!uK/!s8'Q3[O2S3}!tc+~!sb/BZS40!sb+S41Q3pQ3UQ!s;+!#h&%3S!v+/4!s'$3O2S44O2S45O2S46O2S47O2S48O2S49!#4m$3kQ49!#5nH22!#5nF22!#5nl24!#5nc!uU%YQ3oQ48!u^J6!u^H6!u^n8!u^d!uU%YQ3qQ47!u^J:!u^H:!u^n<!u^d!uU%YQ3rQ46!u^J>!u^H>!u^n!$9Zc!uU&YQ3sQ45!u^JB!u^HB!u^n!$9cc!uU&YQ3tQ44!u^JF!u^HF!u^n!$9lc!uU&YQ3{Q43!u^JJ!u^HJ!u^nL!u^d!uU%YQ3~Q42!u^JN!u^HN!u^nP!u^d~Q42g01C_!#DDc!#CQ%!$N'%2S4:Q3]!s6'Q1B!$`f$4;O2S4<O2!~G%!$X6$!#y5%!w'HT!w'HT!w'nV!w'd!#{dRp+02X!u^HX!u^nZ!u^d!#{mRp+02\!u^H\!u^n^!u^d!#{vRp+02`!u^H`!u^nb!u^d!#|#Rp+02d!u^Hd!u^nf!u^d!#|0Rp+02h!u^Hh!u^n!$0td!#|9U2l!u^Hl!u^n!$0}dA!u[$!#wv/!ufK30!ufG30!ufm32!uf`!s]%f!#z^n34!uzH4!uzn6!uzh!#z^e38!urH8!urn:!xnj!#z^X3<!ugH<!ugn>!ugj!u^&g01DoS4=!#F@]!$Fz&!s%$36O1S4>O1S4?O1S4@O1S4Ag01F>S4Bg01FiS4CQ4A!sV&4AO1S4DO1S4EO2Q3!$o?$[O1S4FQ2=O2S4Gg01GAS4Hg01GfS4IQ1@Q4CQ3VQ3pg01HES4JQ4AQ4Fg01HgS4K!sH$FO2S4LQ4EQ2=Q!s:%!sw%MO<g01IAQ3XO1S4N!#bR&YO2S4Og01IfS4PQ1RQ3hO2S4QQ!#d,$1RO2S4R!sU'h!t~%3^Q3i!vx'S4S!s/'T!#b0&!s\$Ug01JNS4Vg01JjS4W!t,%f1O3pB0000i252Ha!wn$5S4XQ4UQ4V!t9'!t-+!x_$5S4Yf1Q4Kg01KNg01L4!t7'O2Q4ReS4ZO1S4[Q4SQ2[g01LUS4\O1g01MAS4]Q!s3'aS4^Q1@!s3$N?S4_!s3+]S4`g01OAS4a!s;'OlS4bg01PKS4cQ4cg01PkS4dg01QKS4e!$#I$R6S4f!wG,gg01RYS4hQ!s<%!wI%iO4g01S@S4jO7g01S`Q!t6&Q4dO2S4kg01TBf0f2Q4KQ2Wg01U4S4lO2S4mQ1?!s9&Tf0f!uk$lO3dg01V@Q1@Q3^f1O3O4S4ni264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q4Gf0i297__arith!s<$9i2:7__sat13!s7$:i2;!s7&2!s7$;!s='<4cstr!s4$<O4O>!$eN,1V_S4oQ1@!vE%W<S4pQ2bQ!|+$WXQ1U!$gF%sp!}31O6S4qQ!$qh'3^Q3^O4S4rO4S4sO3g01XdS4t!sF&4sO3O3Q1=Q!#Pf$!#i4&g01YAS4uQ1<f0O2S4v!z~%4vQ3yO2O2S4wf4f1f2f1!sG%xO2i2=2Hx!zT$=!s+$!t#$4wQ2s!zI$=!s+$3Q!#3G`4DQ4BQ4C!s/$!~e-CO1S4y!yI&zQ4HQ!~[1Q4J!sY$y!~=&4yO2!~N'MO<Q4NQ4OQ4QQ4TQ4XQ4YQ!{z'!{h$Q!{p&Q!{k&Q!{f&Q4!zL-bQ!{R$Q4dQ!{H$!{,&!t9%hQ4iO4Q4jO7Q4kQ4n!y}%!yq%!yh'zf0!y]%!y;%!yG/!y?6Q!y:'Q!y5&DQ4qQ!x[%{O3Q!xV,{!xV1!#mc+!xH/}!xH%|f6f1Q4x!#8X%!x:/|!x:2g01Yk!x03HPO4!#5C$!#sv$g01[7!sK=!#pU,g01\F!sP841g01]S!sB81Y!so%g01^`S4}!#od,~!uQ$!s8'Q2QO2S50!t7$_i!ssCa6S51!ss,5!vF$!s8+!ss&3!ss$b>g01cVS54!#sE&!%&X,!#v\19!#vH/55O2S56Q55O2Q2:!#rM$1!%,nC!s%$3w!#wC6!t#'7Q56O2!tm$d0Q1U!|}/!#3>3p,2HLO8Q1!$7}%e@S58p,1S!|_%59Q3^O3g01e`!sqPQ58!#ui+!sq%:!sq'g3!sqK!#yH%n!y>-hD!scQ!#vO,g01iS!#41Rp,2HFO:S5;Q27!#CL&:Q2;!uA$jdS5<!#BS%LQ1TO2S5=!$I{$!#=+$4uQ1<Q5!uw$>!}$%5>!yY$O2Q!sa+M!%+1%2=!%@_+2=!%B,%S5?!sx6?O2S5@!sx&@!sx4N!%,'07O1S5AO1S5B!t0,5B!t0+C!t06CO2S5D!t0&D!t04O!%0k/!t'%EO1S5F!t0-F!t0+G!t06GO2S5H!t0&H!t04P!u:05A!{E%I!t,-I!t,+J!t,6JO2S5K!t,&K!t,4Q!%2|0IO1S5LO1S5M!t0-M!t0+N!t06NO2S5O!t0&O!t04R!wK1I!u7%P!t,-P!t,+Q!t,6QO2S5R!t,&R!t,4S!u71P!t,%S!t,-S!t,+T!t,6!zl$U!t,&U!t,&g01kj!$g7Gp+02PO7g01m4S5V!$/G,!$%D,2BO2S5WQ4E!#75+O5g01n6!t3LQO7Q!t-;!#60'5E!#5V&XO2S5YQ4E!#7Z+!t@$o?!t@LR!t@A3vO1S5ZO2S5[Q4Ep,1SO5g020H!#3^3ds!#OB$5!sv2!tB$3^O2S5\Q4E!#;R+5!$3v%5\!s+$!s[,f0!sN1pB0124f0p,1Sg021SS5]!tX$1O6!s^/!t8$!s`0g0224!tx:>!tx9!#7h$^Q4?!%<`,5g023A!sO&5;O2!vR33^!#:p9!%CZ'!s8/8!#:k6!%KR,S5`O2S5a!uC$B!sh42!t7:!s28!s%M!t4I2!u36!s$qS5b!w7$4YS5cQ1=!%R}+!s3$?Q1=f0Q1MQ3U!%<^%2S5dO1S5eO3i2>1b!yG$>g0257Q1@!si%!sl'Q5d!#GE%1=!#PS$Q1MO2!#GC$g025TS5f!xx-gQ!$8Z%^!s7&h!s4&59!#Q<,000S5i!#H&0!%BA+5jQ!#S-'2B!#S-'2Q!#S-'5k!s/'l!#RI%!#Rq$2B!#Rq+!#Rk%5m!#Rk/!sk,!#Rk%5nQ5f!#?x2oQ3uQ!u1,:!u13pf2Q4ZO1S5qQ5kf5!s3&rQ4SQ1@!#J@2g026ES5sQ1@f1O2S5t!#JJGg026cS5u!wC$3O2S5vg027FS5wg027mS5x!sL%8PS5y!~s$v!#S,&!ve$zO3S5{Q!s-%|!#K0Ai2?4__x1!vU$!%Q$$?Q1@f0!#F;$f0!s{&}!s-&~O3!v`$?f0!z,&!#RL&@!#R;$!t#&@i2A!s7&5!s7$Ai2B!s7&!#Rn$Bi2C!s7&4!s7$C!sN'D!s=&!tw%D!sv'E!s=&8!s7$E!#Lu%8!#;C%[Q2@O2p+03WO6!#^>%!s@'1SO2Q5eO3g0293S60!#]O_~!$EV'!#Q6$!s7,!zr+1!%\k&S61!#Q882~Q3^!|q&3^O2S62!s}+!sd&!}7'!sr,3!#QU'5gQ!|W25jQ5lQ5mQ5nQ5oQ5pQ!zc$Q!z\%!#Qse!tt%4Q!#Z3'!tg-5!#R-B61!#R-/@!xY%!xv%!xk/!x`/!xU04!w3'!vB&2}Q4EO1S66!#UP+3O1Q5BO2S67!w;:!w#263Q66Q5B!w0&!sb%8!w'~!w'>65!vx,!tW%9!vsD7!vscO@g02:BS6:!#V7%2~g02;I!#\F?6;!#VX$6<!s['!vu&!s?&O2Q!|pd4A!|k,4A!|f+4FO2S6=!|a?62!#fT$Q4L!x7~!x7?!|1%g!x+D=!{yj4AQ!{l'4F!yR&>!#^69!v8&!{]&!{R~!{R@4gQ4hQ!{GF>!{GeQ6:Q!zh+4A!zc-5!#dK$F!s+$!#qoGa!#qoGa!#qoF!#qW%KQ1Mf2!%o9$!#q~Ec!#q~a0124!#Jn%!#I,'Q!#Ju0Q5^Q4?f0!#Jo'4Q1Fp+03]!#Je0!sN%Q1FO5g02<\S6?g02==S6@g02>ES6A!sR+g02?KS6Bp+03_g02@OQ1@Q2YQ1@!#Dr$YQ!%[\%!s9%!$9x%!s=%!#C&+!s5$!#`S,!s6$!#_n,[!z-$!%]l/6Cg02@lS6DO3S6Eg02B3S6Fg02C6S6GO4S6HO3S6Ig02D:S6JQ2]g02EBS6Kg02F4S6L!#tY/!s%e66O1S6MO1S6NO1S6OO1S6PO1S6QO1S6RO1S6SO1S6TO1S6UO1S6VO1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fO1S6gg02G<S6hQ3^O1O4S6iQ2YQ6@Q6JQ4lQ!uw$HDS6j!#Mt&!%s\$6kQ6gO2S6lQ!sb-m!sb%g02ILS6ng02JTS6oQ6gQ5!%tu,5LO1S6p!so%qO3S6rQ6oQ6LQ!tm%sQ2=Q2BO3S6tO2S6u!s}+KZS6vQ6gQ2BQ4EQ!w]%!u@%wO1S6xO4S6y!u8,2]Q6KQ6x!ts/z!sE'!so$5X!so-!sj${O1S6|O4S6}!so4|!so/~!so1Z!so&!w-$70O4S71!sg370!sg-72!w12Q6jQ6kQ70O2S73!sP/4!sP'nQ6oQ70Q3^Q2NO3S75Q!vB$76!t[,!sE%4EQ6gO4S77!tS/g02LbQ6g!sB&8!s\02=Q4?Q6hQ1FO1S79O4S7:!sd2MTQ6hQ5ZO1S7;!tq/<!tq0!s?&Q5!%yE11Q!#Tk/7=O3S7>!u:&?!vo-!sf,4E!t@$bO1S7@O4S7A!w]4h!#E]'1S7B!td/CQ2[Q6!~o$S7DO3S7EO3S7FO3S7GO3S7HO3S7IO3S7JO3S7KO3S7LO3S7MO3S7!w%$OO3S7PO3S7QO3S7RO3S7SO3S7T!#;}Y!#P44Q!#O}+g02NFS7U!#<$8!#?ZD5v!#<?%S7VQ2qQ4c!sz%jS7W!szU5vQ5wQ64!sz&O6S7XO8!#=B:!#PN$S7YQ1@!#C3$f!{2$Z!#P^%1!#l[%2ONS7[!#SW%7\!#:h,?S7]f0!#8='fVO2!#>:^!%ae&@g02OkS7^Q6H!#4g$7_Q!s4&!yC&2S7`O3O1eQ!#:R,!sG$iO4eQ6?!z1$IQ6mQ7SfF!#o7%!sj&lO2Q7`O3!sc5m!sc1uQ7R!yLN!#wV$!#VQ4Po!wc$sQ1@f2O2f!#BY'O4S7a!#B^'!y\9g02QMS7b!x|Vx!s+$!#Vn$!#WB$!&1$%2S7c!#K~&5O2S7dO3S7eQ7d!x^$R1S7f!zY/g!t7H!#Wy&3xO2O3S7hQ7fQ7e!zK'7!{F'Q!uC^!t2'6q!t2%iQ7f!u_07c!#Y<$7jQ4iO3S7k!#F0'!t,E7j!sc&l!s}-!tA'5ZO2S7mO3S7n!uJ+!|lCi2F4__x!#CN$!#F5$@Q!#y`,f1!wH&o!s-&p!}:%q!sH%f0!vl$S7rQ7o!#mP$!sb&f1!uz$S7s!so&2!#[4$7t!#^W$7uO!$mT&7t!sA&v!s^%!u?%wO2!#_F/?!s+$F!#[j%!~2,9O!#[B$9i2G!#Zl$7!s7%Gi2H!s7&!#[S$Hi2I!s7&!#\-$Ii2J!s7&!v9%Ji2K!s7&!vD%Ki2L!s7&!#[i$L!~h&!vA+7_!u^$!s1$!}t%sO2S7x!u\&y!u\,x!u\&z!s]&5Z!#Gy$!~D5u!~D1yQ7Qg02RXS7{!#GR,!#oW0!s0,f:!#KM%!sB,!#_i&!sK-0O3!#I2%!#9lu!#8TF!}u+!#8MB|!u5+f0!u,%!#8$$}f0!#rN,!#aj%!s+$!#8#T58!#I{-!$z`$dQ2=Q3V!#[Z$7~O2S80O2S81O2g02SbS82!s[-81Q4B!#uU,!$+X,83Q!$+X/8!s;$!$G_%!sC3!tK/!yY$85O2S86O2S87!tH$TES88Q83Q84!s+$7g02TnS89!s4$3Q4Kp-0Q83O2O3Q4H!~2&3p!v_$!$0>%3!#8[%g02UTS8:Q3p!$6'$O1i2M1y!sM$!&%I$3S8;!y}7!$4Y&!u_,Q81Q86g02V2S8<!tF&!s%/2P!tR/!s19!sJ$!t#$K!tn%VXS8=!t|+W;S8>Q2P!t|&4O2i2N1m!sc$Ni2O1n!s1$OS8?!vf$R!#cx&RO2S8@Q80Q85Q!tl81d!tlE!sJ$!tl+Q!tg'Q8>Q1d!tb,!t]%!tX'A!x:%Q4MQ7~Q2=g02W_S8B!#YC%!s%%3VQ3V!tD:4I!#fT&Vf0O!#T+&3S8C!$8s,S8DOBOBS8EO<O6!~4H!#p7$!yw%F!#p7+85!#^['86!#p7'8G!s/'H!#p7/85!#p738I!#p7/!sk,!#p7%8J!#3W+8GQ5rQ5kf8!#o`$8K!#3dD!#?o;XDS8L!#4$77V!#4BC4hg02XhS8MQ!#ho'!yM%NQ1<O3S8O!#?W&8P!#>l,!t@:!#H'B!#@P/8QQ8PO7S8R!#G5C8!v<$1YQ7ZQ3pf0!$8:$8!$ib%!w8$f1O2S8U!~3$!$&Q%S8V!#G>/8W!#6<-fW!#G?&i2P!#oy%!#6I$P!#6OWPi2Q!sm%3!#_S$Q!#6f$O4O3O6O8Q1vQ4]!&&h$8XQ8X!#]U&wQ8XO1S8Yg02YKS8Z!$&,,M!#<R&Bp+03`Q6EQ6FQ6GO4S8[!#HU$8\Q2BO2O1Q4EO4g02ZKS8]Q8Xf0O2S8^O3!#I6'ZmS8_f0O1Q7^Q8[Q6xO2O3O2i2R2bs!w2$R!#=26y!#=20zQ7P!#<0Xp-0!{MX!z-;7Vg02[j!sB7f3O6S8`O7S8a!#Fc+!#N8Ci2S4__p!#wn$SS8b!u%&!z:$!yz%cQ!#N-0!s+$SS8df0Q5!yw/T!#C+&!yfX!#N8+!#BC&x!#M9%!#Mx6z!wi1}Q7OQ!#Ap/!$1/0!s0,f9!#Ap%!sB,1!#Ap&!sK,!#Apb7|Q7}f0!$2X,!#@Jc!t~,81O2Q82!s80!#@#/!$Dd-8eQ!$Dd/!#@#$!%F1%!sC46O2S8gO2Q88Q8eQ8f!s+$gQ89!s/$e!#?_&e!#?_A8;!wB7!#v-&1!#?51Q!#:nM8FQ8HQ8IQ!#9W6Q!#9P$8SQ8W!wD/!#Uk1!#5GY!s+$!#5<5!#54-8YQ!#5#48\Q5X!#4a'Q!#4R+Q!#4M0|!#4M$!#4G<}!{\1~Q7N!z_Z8bQ!}w%3!vD-S!}wr|!}w>~!uA071Q7M!}w1!$:p&p,1Sf8!}k%!$;h$!}e&!s?$!}_j!$:O$!us`!$Ku%!}S&!s2&!}M'lQ3p!sE+S8!$s3%!s=-!}/$i!}/%3lQ8h!s+$iQ89!sL$l!}/&3l!}/D!vR'!|{%!uO$!|uz!#:xn8Q!#Z}PmO2O3S8jQ7fQ!#CS$8NQ10Q3gO1O3S8!#Yh&S8l!#CM-!#BYC!vv$!#BA&0O2S8m!#XT+mO2S8n!%Fx$8oO2Q!#BO0!y]%p+01g!#3u~!#3uGZ!#3uD7!uU$p!#3x?71!}]12Q7L!|x[YQ7]!vA%!#Ea+!v8X!#3o3!u@%q!#3r:72!u;14Q7KfG!sh13!#ee:74!sc16Q7J!#4;0!#[m&!#z1$NO2S8r!$A4&=O2S8s!#[f$5df0!#|M'4!#fQbQ!#f3C!#ci:!#dxB!|c%!#dby2N!}o%t!t2$!#dFH!#d8%v!#cwK!s+$!#co,!#cP$8n!#cF5!wv%uQ!#c1&7!&+s$!#bs<!z~$:!#;o/G!s+$H!s+$I!s+$J!s+$K!s+$!#b+'\Q!$M/-!#b:&8q!tR$Q!#a|&!#aq$8qQ3^!#aq976!zP17Q7I!#;e1!#3'Af1!~z=!$N]'!~u-!zp&!#=5,p!$O31!#f%+6!$/F&!s@+!#H+&!sI+!#H'j!ty+!#H&c!t{+!#H%&!s7-!#=Y&uQ3p!sO1S8v!#=^%!sB26O2S8w!#=c%uQ8v!s+$wQ89!sQ$u!#=c&u!#GlD!w#4!#^&&!ur'2S8x!#=u~!#=u~!#=u+!#q^$!#=L,y!#=LV!#=B$7r!#=8%z!#=85!vW+p+01S!#=={!~K1!#=KGp!~P%!}O<8\!#=@@7!~t18Q7HQ8x!#;+&_Q7_!#:|68!s\1:Q7G!#HU0!$6l%Q1Ff0!$:Y0!w<%F!~,d!$JBe1FO2S8{Q5wQ8{!$=tB!u/'Q1FO3!$>#`Q58Q1F!#mc3?O1S8|O2S8}O2S8~!#3Z%FQ8~!#TV/!u,$90!~W$FQ8~O2S91!#3Y$!s<+!t&/1fO2S92O2S93O2S94!#3i$90Q91!s+$4Q89!s/$0!#3i%90!#3iEFQ1F!#3]&FO2Q8~Q93Q!#lL^!#k_'8@Q8}Q92!#kT_!#j{-8|Q1fQ!#jvM8C!{#$f!uW'fO2O<OBOB!#6&?!#jT$9!%,y$!wt&!s4$!#jQ$93!#jQ'95!s/%!#jN/92!#jN2!#jK/!se,!#jK$!|/?95!#75%!|5C!#hq\!|A-!#DF?{Q4h!#N'/1:O1O3!#DV+!}$<!{65B!sc$S96!#@s$!}=0!#MF~!#MF7pQ2=!#6y$?!#MF>9!#Z=A7:!#6K0<Q7F!#5j~!#5j:!xD%7m!#5_B!#ac%Z!wE2!#5\T3]Q7`!#M`&;!#F38<!v:1?Q7E!#LqP!#?rT!$3vcvQ7dO3S97!s-&8Q7f!#L6&:O2!|DH!$1-%7O2Q7fQ97!#Mln64!t,&7=O2O3S99!$2Q,{!$3B$9:!$3BH|!sa,!s}+5`!s}%;!#N8KQ1!$2x00!$2p$9<!%,6057Q9<!#NI/Q3^!u<$S9=!sa&!$wZ%9>!#SL$9?!$04'9>!sA&@Q5a!#Nk2!#Ne%fP!#Cb/!#NaI!$1g'`!t[$!#NS17`!v0%!{F8?!{F1AQ7D!#B#0aQ4EQ5bQ5bf4!#nA&bQ1!#n:'b!#B#~!#B#J5bO2S9AQ5wQ9A!#B#H!uI$!#B#f5b!#o@+b!#o93!tg$BQ3p!sN'S9C!#Aa%!s<+6O2S9D!#AK%BQ9C!s+$DQ89!s/$B!#AK&B!#n|EbQ5b!#nn&b!#dpz!#=j|!x+-!sS?9AQ4hQ!$%''!#=ZA!w/'!$#U$!#=J~!#=JC!#p@%!$Gp&!}O%!#cwB@!#=WBA!}{1!$O1'!}Gz!$M5V65!$M51!#LVB!$n2%3^O3Q!$Lp&!}cb!#eU2B!#rF<7CO4eg02]4!vs%O2O6!s$Eg02]US9E!sq0!$T1%iQ7TO3O4S9FeQ9Fg02^\!s?$!tG-8[!'?:$6@!x3$!s/%!$Ts&!$UK'!$V?'!$Vq'!$WD'!$Wi'!$X4'!$X_'!$Y:'!$Yb+!$Z5'!$Z]'!$[8'!$[`'!$\@%Q!$]H&Q6i!yt'!$ap-!s$;S9Gf0O4Q!v2/8[Q9GO4S9HeQ9Hg02_jS9I!wa$!$yz&aQ2FO2S9JQ!'XV$Y!sD3HO2S9K!'F;29L!sQ6@O2S9MQ5eO3S9NQ4VO2S9O!${B$_Q9IQ9LQ9Op+03^!s4$NQ4Vf5Q1KO4O4!%Ep$!sx%9JQ1M!$1\+a!$1\-9PQ6gO!$hh'!sW&K!sW&9PQ6LQ6eO1S9Q!sL4M!sL+g02`EQ6sQ6hQ2BO1O2S9R!sV&4V!#=Y$S9SeQ9Seg02aMQ9P!u\&YQ2a!$2\$bUS9TO2S9U!%QF%9TQ1JQ6gO!xy$!s=0QQ9Q!s=6RQ9R!'D^$9U!xV'S9VO3S9WeQ9WQ9IQ!#xV/1!%G_H!s%~!s%12!%Ic/!s$uS9XO1S9YO2S9!&Tm%!#>1'2CO2S9[Q3pQ2CQ!sJ%\O2S9]!sM&4:!vU$!$k|%4!{O$^O2S9_!sn'!#en0!si%`O2S9a!sH&!$H$2!wF%9X!tj%bO2S9cO2S9d!sV'!$/W1!sI%eO2S9f!{x&gO2S9hO2S9iO2S9jO2Q9IQ3lQ9Z!#9=X!$8Sr8QQ8`O7S9k!#e8+Q!#paGSS9l!$8-+8mf!|g$mQ8U!$8-59nf0Q3n!#{Y+!$,2`!vY~!vYN`Q8lO7S9o!vY+!#Ml@v!%&;+!z<%p!#iX&9q!w9I!w6+f1Q8oO2S9r!$C:$!sv%s!w@5f0Q3l!w=jO4Q9IQ9]Q9j!s/$[Q9\!wQ~!wQN!#me@d!$Ga09t!{Y&u!w~I!$HI%!#^V&!wpRQ3]Q55f0O2S9v!|2%w!#a0&>!#yQ5!wx$j!#yT$+01k!|8~!|8~!|84!|$C!#rO/9xO7S9y!|eJ{Q4hQ!|Z+!|WU3]f0!#s'$9zO2S9{Q3pQ9>!|b$!we9]Q55!%>w$2S9|!wrk!|m&_Q9iQ9IQ4:Q9^!#K2Y9lQ9nf0Q4<!%4S'+01M!yb~!yb~!ybW!#6d$4;!#_~'!#_I,!#7KFg!yda!tG$2!#7A$4F!y]:4:!wcn!yS&aQ9hQ9IQ3uQ9`!ySb3z!#{f1!#=J~!#=J~!#=J1yO7S9}!x}+!#<jWzO2S9~Q!#<`:u!vXo!xI&dQ9gQ9IQ83Q9c!vl~!vl8a!#DLT:0!t=&8c!#DB8:1!$UJ2W!yy~!yy~!yy5P!#3uQ!#DB$b!#4\+!w%J2!zS0T!#3y&9b!#3y6S:3f0Q4~!w7m!zX&fQ4V!zX$eQ9e!#3{Y:0Q!x~%!$PQ-V!x~~!x~<Q:2Q!vH$52!tYmO4!#XI'!#XO,!#R;%g02c]S:4!#XQ%b!#XQ-:5Q6cO2S:!%GC%:6Q9YO2!#R|1:4Q:5Q6dO2S:7!sO&7!sO>eO2S:8!sO&8Q4F!sO;fO2S:9!sO&9!sx>wO2S::!sO&:!{2%!sO8{O2S:;!sO&;!sO'!#Y~&!#Z+%:<eQ:<eg02daQ:5!#Z#%4IQ1@O2S:=Q2c!$'z%6cQ9YO4S:>Q2YQ!s@0d!s@&?!s@4eQ4FO4S:@!s@4f!sZ&A!s@4wQ9bO4S:B!s@4{!s@&CQ2[Q:=O1S:D!#`</:EO2S:FeQ:FQ1KQ4VeQ4Veg02ej!xa&c!xa-Q:DO2S:GeQ:GQ9Ig02g3S:H!#d+,!sY$d!y<0IQ2cg02h;S:JQ2WQ6tQ2]O4S:KO4S:LQ1YQ!si/!sV$Q!sQ&r!sQ&MO4S:N!sQ?75!sQ&OO4S:P!sQ@>!sQ&QO4S:R!tO@oQ6sQ5Z!%Ai$:SQ4lO4S:TO4S:U!s_E!#^d'2MO1S:VO1O1S:WQ5ZO3S:X!st&!xD$Z!stH6pO1S:[Q:WO3S:\!sg&!uC$^!sgE96Q:[O3S:_!s_&`O4S:a!tHH:VO1S:bQ96O3S:c!sg&dO4S:e!v#I9O1S:fQ:bO3S:g!sg&hO4S:i!sgE2=Q:fO3S:j!s_&kO4S:l!#]a$:mO2S:nO2S:oO2S:pO2S:qO2S:rO2S:sO2S:tO2S:u!#]z%!~S$8!s>$vQ3]Q5d!$t#$:w!#=>~!#=>5!#U>P!$%Y'S:x!#<uJy!tj&!#U0+?O2S:z!#<r6{!#U60mO3S:|!#9Q^S:}!vo~!vo8!#THJ|Q7f!#yF+S:~!#H8O9{Q3]Q9!&+5$S;0!#H97!#T,,mO3S;!$N|_!&5H%!x1$!#yM$:I!%6]$;2!$,O$;3O2S;!$+H&;!%9Y$!to&5O2eg02iAS;6!s_$tO2eQ2Wp-0Q4t!|x&:KO3g02jFS;7!}B04o!sH-S;8O4Q!sm%;8O2n010!s#$20101eQ:LeQ9IQ:NQ:u!|{,5[!$/<'!#i]'6q!tn&!y:~!y:8k!}'O!%>~+!y7P!$d|$^Q7w!#ZH:!#Qy0U!#J~~!#J~s!#QZ,!#cf@i!|u0!vaQ~Q3]Q7s!%yR2!#R&;U!#G-d!|p5gO2S;9!%@-%!|j'9!zz,O2e!{s&6r!|b7MO3Q!|]<MO3S;:!|],:!|]6N!|]%PQ:t!$^;1!$U^&8r!~D&;!$]X'!#r#$;;!#Y]b!#o|'i!z]~!z]v!#o]I!$et$!z]Zr!wB$u!z]>l!v\jO4!$Y^2!zf470O2S;<!$d{%!zf'<!$eI$!zf175!zf7O!zf?OO3S;=!zf,=!zf6P!zf%RQ:s!#8E,aO2S;>Q3]Q9=!zd&?!zSZ!$>4_!#Aw%!$Cg&!$3R;;!%oxa!uR~!uR<!$G4$!{++!uR=?f!%ugb!#5w5!%[&';!$Gn%!z<+!$H}$!z<3>!z<7Q!z<?QO3S;A!z<,A!z<6R!z<%UQ:rQ!$-&%!tv'2C!%SK$;BO2Q:w!%>Y'!#O<$2S;CQ!&\h%2kJS;!+Bx+Q1MQ;BO1S;E!$<^$4lO3S;F!#@?ZQ!#`Yn9tQ9xO7S;G!#d,+!%BZ\!$M`&7mO3S;H!#G<&;IQ:~!$L{H1YQ9vQ9zO2S;J!wF09>!wF&KO2S;LQ;0!$L77!#GM$2S;M!zb_Q9IQ;CQ;!$W6~!$W6;7m!vk$z!}?DC!}?ag02lJS;N!zh,;BQ4E!#Qr~!#Qr@;I!#QEI;O!#QE+;L!#Q:5;PQ!#Q%`!#P~~!#P~^!|p$;H!$WR$;Q!#?^US;R!#Q4/3UQ;KQ2!#6a&!vk7SQ!#Q'`Q4Bg02mYS;TQ2!&<B&EO!&^9'3!&Bx&;U!&/6+;TQ3VQ3]g02n3!s]+!&7y,!&fJ3!#>H~!#>H45Q7f!&f`E;U!#;tbS;V!&fG+;BQ4vO2S;WQ!&fC%UQ;BQ7~O2S;XO2O2S;Yp+02Gf1g02nUS;Z!sa-uQ1<f1O2S;[O2S;\Q3pQ;[Q;XO2S;]!#:r$!s<+!t%%2=!#i$%;^Q88Q;\Q;]!sJ3!$o4-=O1S;_O2S;`O2Q8:Q;!vz$!$V;>;[Q;[!$V;%!tg%aQ;XQ;`!$om83U!$omD!sJ$Q!%\C73U!%\C9;bQ;B!vE$!tX%BO2Q7~Q;_Q8D!$of$f0O4Q;^!#=N\!~{6!%3^D!#=#V;HQ7fQ7c!z]+!#9g?cQ4hQ;Q!$+w4!tIW97!tIT98!tI+S;c!#4vG!%3u&!#>a%UQ5}!#>^%df1!#xt&3UQ;d!#3a%e!#qe&3]Q7of!$-;%2Q7p!{D%f!#5P3Ff0!|@&<O2!$dT$:O3S;g!~-_i2T3Hx!~q%TS;h!zB&!&q'%O8!#v82!u:$2!uQ&iO2Q;5!}]&!#EF%Q!#EA2iO1g02o<S;jQ2AQ2B!%@+%!#EP%!#Gl%!#GL0:SO4!#Gu4T!#Gu>TO3S;k!#Gu+k!#Gu5U!#Gu$ZQ:q!#Gu5:WO2S;l!#8V$;B!#IX%!sL&!#oE$2S;m!u]:lO1S;n!#Gx-o!#Gx~!#Gx4!#GYp!$%W$!v1%pO3S;q!#Gd'r!~IG!$br,!#H6F!#H'4!tI%sO2S;t!wW$!&jX&!{~/Q!#G}emQ;o!#=H~!#=H:;pQ!$x5G;m!#Tja!#Gx/l!#Gx~!#GxDr!#DCJu!#Gx,t!#D36v!#Gx~!#Gx~!#GxGq!#Gx%w!#GxWx!#Gx3s!#Gx@y!#Gxb!#DB/l!#DB%z!#DB,l!#DB%{!#:|$|!#DB%Q!#D=+l!#BJ%}!#D3&{O2S;~!#9T%}!#Cg,l!#D3+<0Q88Q;}Q;~!sJ3;_O2S<1!#C{%}O!#C{G;aQ;{Q<1!#Cp_;b!tN$l!#C?&l!#C?8<0!#C?~!#C?jq!#C?Tw!#C?4!#A|]:WO2S<2!#A|/<!#xk%<3O2O2Q!#Ac6Q!#AN`!s+$TS<4!#AGI!tt%5!#>{%i!#>{,!#>p:<5O1Q!#AJ$5Z!sf$!#AJAX!#AJ6Y!#AJ>YO3S<6!#AJ'<6!#AJ5Z!#AJ$^Q:p!#AJ6[O2S<7!uM&l!#AJ1[!um&8!uX:7O1S<9!#AJ,<:!#AJ~!#AJ~!#AJ,!v1$;O3S<<!#AJ&<=!|TG!#AJd!tI$>O2S<?!wW$s!#AJx<8Q<:!#AJ~!#AJ:<;Q7fQ;p!#AJB<8!#AJm<7!#AJ~!#AJC<=!#=mI<@!#AJ+<?!#=]5<A!#AJ~!#AJ~!#AJF<<!#AJ$<B!#AJV<C!#AJ2<>!#AJ?<D!#AJn<7!#AJ$<E!#AJ+<7!#AJ$<F!#@Y$G!#AJ3<7!#AJ$<H!#@h%<FO2S<!+Zn%!s<+!sr%!#AJ+JQ88Q<HQ<I!sJ3!#AJ$K!#AJ$<HO!#AJJ<FQ<K!#AJb<7!u}$K!x;$7!#AJ9J!#AJ~!#AJi<<!#AJS<B!#AJp!y+$L!#AJ0L!#AJ%M!#AJ~2TS<N!#AJJ!tt$O!#>{$<5!#>{,!#>p;O!#AJ':W!sf$!#AJA\!#AJ6]!#AJ>]O3S<P!#AJ+P!#AJ5^!#AJ$aQ:o!#AJ596O2S<Q!uM&7!#AJ0!$Jk$2S<R!uX:QO1S<S!#AJ-T!#AJ~!#AJ~!#AJ+!v1%UO3S<V!#AJ'W!|TG!#AJc!tI%XO2S<!#62$>!#AJyRQ<T!#AJ~!#AJ;UQ7fQ<!$1ZC<R!#AJnQ!#AJ~!#AJDW!#=mJZ!#AJ,Y!#=]6[!#AJ~!#AJ~!#AJGV!#AJ%\!#AJW]!#AJ3X!#AJ@^!#AJoQ!#AJ%_!#AJ,Q!#AJ%`!#@Y$a!#AJ4Q!#AJ%b!#AJ&`O2S<!,<l%!s<+!sr%!#AJ+dQ88Q<bQ<c!sJ3!#AJ$e!#AJ%bO!#AJK`Q<e!#AJcQ!u}$!#AJ$Q!#AJ9d!#AJ~!#AJjV!#AJT\!#AJo!#8W$f!#AJ0f!#AJ%g!#AJ~2TS<!#v7J!tt%i!#>{%O!#AJ-!#>p:i!#AJ+[!sf$!#AJA_!#AJ6`!#AJ>`O3S<j!#AJ+j!#AJ5a!#AJ$eQ:n!#[n6bO2S<k!uM&Q!#[n1b!um&l!uX:kO1S<m!#AJ-n!#[n~!#[n~!#[n,!v1$oO3S<!%>4'<q!|TG!#[nd!tI$rO2S<s!wW$X!#AJylQ<n!#AJ~!#AJ;oQ7fQ<U!#AJCl!#AJnk!#AJ~!#AJD!%-tIS<t!#AJ,!%-m5S<u!#AJ~!#AJ~!#AJGp!#AJ%v!#AJWw!#AJ3r!#AJ@x!#AJok!#AJ%y!#AJ,k!#AJ%z!#@Y${!#AJ4k!#AJ%|!#AJ&zO2S<}!#9O%|!#@~,k!#AJ,~Q88Q<|Q<}!sJ3;_O2S=0!#AJ%|O!#AJKzQ=0!#AJck!u}$!#AJ$k!#AJ9~!#AJ~!#AJjp!#AJTv!#[npbO2S=1!#AJ/=!$Es%=2!#AJ~2TS=3!#[nJ!tt$4!#>{%!#v:-!#>p:=4!#AJ'96!sf$!#AJAc!#AJ6d!#AJ>dO3S=5!#AJ'=5!#AJ5e!#AJ$iQ:m!#AJ6fO2S=6!uM&k!#AJ1f!um&7!uX:6O1S=8!#AJ,=9!#AJ~!#AJ~!#AJ,!v1$:O3S=!#Wv&S=<!|TG!#AJd!tI$!{_$>!wW$r!#AJx=7Q=9!#AJ~!#AJ:=:Q7fQ<o!#AJB=7!#AJm=6!#AJ~!#AJC=<!#=mI=?!#AJ+=>!#=]5=@!#AJ~!#AJ~!#AJF=;!#AJ$=A!#AJV=B!#AJ2==!#AJ?=C!#AJn=6!#AJ$=D!#AJ+=6!#AJ$=EO2O2S=F!#AJ3=6!#AJ$=G!#@h%=EO2S=H!#7$$!s<+!sr%!#AJ'=IQ88Q=GQ=H!sJ3!#AJ$J!#AJ$=GO!#AJJ=EQ=J!#AJb=6!u}$K!x;$6!#AJ8=I!#AJ~!#AJi=;!#AJS=A!#AJpfO2S=K!#AJ0!$ah$S=L!#AJ~2TS=M!#AJJ!tt$N!#>{$=4!#>{,!#>p;N!#[n+b!sf$!#AJAg!#AJ6h!#AJ>hO3S=O!#AJ+O!#AJ5i!#AJ$l!%P0%1YQ!%>K$=6!#A70!%?a$2S=P!uE98sO1S=Q!#A7-R!#A7~!#A7V:x!{SG!#@IW:z!vS$=!#@3yPQ=R!#@3~!#@3:4iQ7fQ=:!#@3CP!#@3m8sQ4EQ!%Ak~!%Ak`xQ1@Q9:!#=9%S!#=9WT!#=929?!#=9@U!#=9n8s!#=9%V!#=9+8s!#=9%W!#<H$X!#=938s!#=9%Y!#=9&WO2S=!&+7%!s<+!sr%!#=9+[Q88Q=YQ=Z!sJ3!#=9$\!#=9%YO!#=9KWQ=\!#=9b8s!u}$!$kf$s!#=99[!#=9~!#=9i9:!#=9TS!#=9o!#<z$]!#=90]!s=&^!#=9~2TS=_!#=9=!%J#$=N!#<~-!#:_9;3!#<~+!#t5$!#<~Aj!#<~6k!#<~>kO3S=`!#<~+`!#<~5le!%bf1!s$,g02o\!t%0!%_\$!t+$O2S=aQ:KQ2YQ=aQ:M!s/'O!s/'Q!s/'T!s/'Y!s/']!s/'`!s/'d!s/'h!s/'kQ2[Q=a!&@N:S=bO4S=ceQ=cg030ep,2fxQ1Zg0321S=d!'zE9{O1S=e!&8s/=f!uO$WQ2]!s/&4l!s83!s/5!sJB[Q2W!u27S=gQ2YQ1wQ9TO1Q8]Q9T!'Dz$!s<5|!s<770!sR8g!sR89!s<8@O2Q2[!s<'!+#B1=hQ9VQ:EQ=bp+03eQ6CQ6D!%b7$Q1~!++Z-g033?Q6hQ22O1S=iQ2Y!tZ$L!+:'%!s4+!-<|'=j!s<'s!sE,4>!sS/4?!s40@!s40A!s40D!s4+70!s=,66O1S=k!s7'g!s/&9Q!s8'hg034HQ1!-vZ'=l!so,9!s/'B!s/'@!t%-S!tN/6T!s40UO1S=m!s7-VO1S=n!s7-WO1S=o!s7-XO1S=p!s7-Y!sx0Z!s40[!s40\!s40]!s40^!s40_!s40`!s40a!s40bO1Q2[!y'%3!s$aS=qQ2Yg034fS=rg035lS=s!%b2%4EQ=p!&FN$=rQ!s=%:f!s=$o!s=3b!s=$n!s=296!s=$m!sT3[!s=$k!s=3WQ!+$X$4EO1!sB2!+$t$=j!&Gn$=r!uq3S=tQ=eQ!%lQ$!%mj'!%mY'!%mH'!%m7'!%l~':CQ!%m/12~Q9b!tN%!s=0!%1c%!sB736!s=84>!s=9?!s=9@!s=9A!s=9D!s=9E!s=86!to96M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=%!%u20!s$c!t4$JQ6t!s/'r!s/&75!s/'!};%JQ:S!s/'X!s/'\!s/'_!s/'c!s/'g!s/'jQ2[Q:J!~G5u!tR/!#@v$:JO2S=vQ!%o~$!tK%6t!v&%!s=05!s=86r!s=&[Q=v!t?'Q=u!t/&!s%%9TQ1@O2S=wQ4IO2S=xQ9TO2S=yQ2cQ!s4$!s/$wQ4IQ2c!sV%!+2n,O4!#XS$7@!tO&!s^@70Q2=O4!&z&$79!sYJ3^!t4'!&WF&!tlBgQ5Z!tg+0!sYKX!t4+|!sYJ2B!sY+x!w/&y!xH29S=zQ9GQ4KQ2ag0372S={Q4]!&^[$2S=|!t%$!s9+Q!sU$O4S=}O2Q1?Q=|g038;Q1ZQ=dQ=fQ4lQ=gQ=hg039<Q1~!#Ag%3W!tc$CO2Q=bO5Q!&_f&8Q=}O3dQ4mg03:HS=~Q16!'@\$6f1!+n0$1?Q16f2O1f1f0!&h-'4uf3!,0b$u!-ye$O3S>0!#LH$!sI,!$tj$!s/$!'0^$!ss%3O1f!'+W%1000S>1Q>!s\%6f4O1!t$$!sB&g03:f!,-'%3f0n20!#JE&12!s-%0i2U2b!#Lg$Ui2V2b!'ej$V!s+$OS>2Q!uM4>1pB112U!s+$V!s+$OS>3f0Q1<Q20Q1MQ1~O1S>4!'/d&~!w7%!uM$!sK%!uO$Q1<Q>4O2O3dO4i2W1!&vh$Wf4f3!u+&L!+Kr,Yg03;JS>5!&%O%f!&%O->6g03<OQ=zO1S>7!w3%YQ2V!#Nd%!/#X$3=Sg03>[Q9Vg03?cO2Q>7O2O2Q2]O3S>!&iu$!/=J$f1O2S>9!&cP%!-%X6!t`$@fS>:!#Md+>6Q=zO4!+Md4!-'[2!sA&!+i+$7^Q!u7$Aj!u7&;O2O1g03BlS><Q>6!s`%g03D3!sH&=O3!so$!#Pe$!#Qr%2O!,aB-YQ!vJ+g!vJ0>Q!v@0!um+!ud+i!ud8Q!u_0>!u_:g!u_C>Q!uU%Q><Q>>!su'!uF9!+QaIi!tB1S>?!+Qd9i!#Tk$!+QdK!+DP$>@O3S>AQ!+QkFk!yN%BO!,P/]!x'2i!x'0C!x'=!tD4!wz3C!wz/>?!wb5C!wb/C!wb;!tl0j!tl0DQ>7f1!tl5!v>+l!yqFD!yq:j!yq:1!u5'D!u5/D!u59!yiJm!yi3E!yi:m!yiG!ySJo!yS%F!yS_!w_+l!&8z->7f3!w\51Gf6f1O2Q!tA4!wY2!sx%m!xY0G!yc0E!wT+4!wT'G!wT/G!wT;!t`47!t`$!v/$40!yDE!ti%n!ti0H!yW:n!yW:5!u%'H!u%/H!u%7!yUI41!yU3I!yU941!yUm43f!,]0a!wP29!wP-2!wPJ41!wP0J!y;0I!w8+8!w8'J!w8/J!w89!t572!t50K!x_942!x_:9!tM'K!tM/K!tM5!x]J5!x]3L!x]:5!x]n7!x]c!vt54!#3:-!x$/L!vY+<Q!&|u,45!wM0M!vl/M!vl7!vW3!-1z1S>N!t7+=Q1M!#ba$>Og03E6S>PQ!s%4!sc&;Eg03F8S>!$n@$uQ1!,86%46Q2T!uz&3Q;nQ!sH8>!sH+<9!sH8!,8z$5B!/F'$>R!sV,S!sV?F!sV&S!sV,m!sV?I!sV&!u$,=8!sV?M!sV&U!sV,Q!sV?P!sV&!&M\&!w_'S>W!#u9+!x`%!wO2!x`+6!x`0XQ=i!x`+X!wS&=t!x`>7!}I:>Q>OQ!xP@!uO67!xKD7!xKD7Q!x=C7Q!x/C7Q!wyC7Q!wkC7Q!w]4!~9%ef0O1Q>WQ>2Q!#M~'3Q>O!#Mv%!#Im$!#Mv-3!#Mv+OO!#Mv$!#Mq$!#8&&H!sM$2!,@{&<!sj$dO3Q>OO3Q!,5y$>O!sQ$!x-39!x-:@f0!x,T9!x,D9!x,D9!x,D9!x,D9!x,D9!x,D9!x,7012>f1Q23f0O6!vj58!vj:?!xN$!vkR8!vkD8!vkD8!vkD8!vkD8!vkD8!vkD8!vk6+043Q1Xg03G5S>Y!,&R]!s['2dsQ;B!tM6:!vi&S>ZO2S>[f0!$98w!$2>@{Q7fQ!&+m'!$8PD3]Q5}Q;dO2!$%T$!,9j1!$%TXS>\Q3]!,Z7+VO2S>]Q;BO2eQ5cQ4I!vZ$!&9Y$UQ;B!+Op'S>^!&{A%!#\:$!v`~!v`:!%~W$!+ZlI!v`&;ef0!v_p!s{$X!v$&eQ3WQ1xQ>[O2g03HES>_Q4EQ>ZO2O6OC!/eIN!~l1[O3S>`Q>`!,$v$<Q!|/`!#3pA;!#3p,S>a!|W&l!sP9>!|W%bO2S>c!|W~!|WCq!|WR<2!|WrdQ3]Q>]Q;l!|J:l!|J-e!|J~!|JHw!|JU<3!|Jw{!|J3cO2Q!|E&b!|EXQ>aQ;nQ>cO3S>fQ>f!|Bk!|EB<!#=7C<!#=7,S>g!|g%<7!sP8!#=?$S>hO2S>i!|g~!|gB!%\}'!|gLL!|grj!|g&<7!|g9<7!|g-k!|g~!|gG!%VF$!|gRM!|gv<F!|g3i!|g,h!|gZgQ<9Q>iO3S>lQ>l!|gn!|jB=!|jD=!#F{C=!#F{,S>!#DN%<Q!sP9S!}4%nO2S>o!}4~!}4CV!}4Sf!}4rp!}4'Q!}4:Q!}4-q!}4~!}4H\!}4Vg!}4w`!}43o!}4,n!}4ZmQ<SQ>oO3S>rQ>r!}4q!}7B>!}7D>!}7D>!#Q4C>!#Q4,S>s!}Y&k!sP9!#O%%tO2S>u!}Y~!}YCp!}YR=1!}Yrv!}Y'k!}Y:k!}Y-w!}Y~!}YHv!}YU=2!}Ywz!}Y3u!}Y,t!}YZsQ<mQ>uO3S>xQ>x!}Yt!}\B?!}\D?!}\D?!}\D?!#[jC?!#[j,S>y!}~%=6!sP9U!}~%zO2S>{!}~~!}~B=;!}~SK!}~r|!}~&=6!}~9=6!}~-}!}~~!}~G!$~s$!}~RL!}~v=E!}~3{!}~,z!}~ZyQ=8Q>{O3S>~Q>~!}~w!~%B@!~%D@!~%D@!~%D@!~%D@!#fmC@!#fm,S?0!~K%8s!sP9V!~K$?1O2S?2!~K~!~KB9:!~KS]!~Kq?3!~K&8s!~K98s!~K,?4!~K~!~KHS!~KV^!~KwW!~K2?2!~K+?1!~KY?0Q=QQ?!z|$5Q?5!~K&g03IUS?6!$+NFC!,j&F4C!$+KmE!$+K]fHQ?6!uD>B!#te9IQ!0Ok'!uU7!/-P/!$3''IQ2>O2S?7!0ME,!sG3@O2S?8Q2D!sA5!0L\&!s>3!0LK4!sH3JO2S?9Q>@!sA5OO2S?:Q2R!sA5!0K,+!wA31GfK!$5G,!/0BV!#8P4!#8SAA!t_$S?;O2S?<O2S?=O3S?>!#8_8A!#kT&??O2S?@O3S?A!#8h8A!#b>&?BO2S?CO3S?D!#8q8A!#X[&?EO2S?FO3S?G!#8z8A!#NS&?HO2S?IO3S?J!#9'8A!#C~&?KO2S?LO3S?M!#x{8A!#9+'NO2S?OO3S?PQ9I!zw5A!zw:HQ23Q?P!zx-!#3%N?PQ?P!~s&S?Q!{Y%Q?P!t@$O2S?R!s9$7!t0$!-L'$S?S!yo0H!{k&T!0V2-?U!sJ3!{n$V!{n$S?W!sD3FO2S?X!0UR$?Y!sD3!w8$Z!+622?[!sN3!{}$\!{}$S?]!sD3!|$$^!|$$S?_!sD3!zJ$`!0T5&?a!|16J!|1-!/rs5S?bQ2`Q!0QU&Q?PO3S?cO2S?dO2S?eO2S?fO2S?gO2S?hO2S?iO2S?jO2S?kO2S?lO2S?mO2f8Q9IQ?QQ?mf0!s1$RQ?lQ9I!,w?$Q?P!&}@%?<O5Q1Y!s=-l!s=$?O5S?n!s@0!&BS$?BO5S?o!s@1!zU$?EO5S?p!s@1k!s@$HO5S?q!s@0!%L5$?KO5S?r!s=,!%3?$?NO5S?sO2S?tO2S?uO2S?vO2S?wO2g03IoS?x!sX$M!u>+Q8sQ?OQ!s>&J!s>,=6Q?L!s>'G!s>,<kQ?I!s>'D!s>-QQ?F!s>'A!s>-7Q?C!s>'>!s>,;lQ?@g03K=S?!0JQ%!&rd&!sF$!#tn~!#tn8HQ5w!$%tN1!s+$;dQ;d!zP$!#?{k!uqY;OQ;P!'Tp/2JO3S?z!tZ_S?{!t][RQ;!'Rd0!t]%!%Qr`3]Q;!%s&$eS?}O8Q?{Q?!%;vYQ;uQ;vQ!v?c~!#H82>e!%:j%!#H#];xQ;yQ!vKf{!vK&@0!#F\&@O2S@1!#F_&?O2S@2O6S@3!u>0!+[i$;XQ;lO2S@4!uO&;B!#?a'!#JRx!+a[V!$1+$!$'5,!$$5D!~E+!~GG!v&&eQ<2!%dR%3Q;dO!$'tpQ54Q!w,%;{!w,&eQ@1Q@2O6O=!{N`<@Q<A!{Nc@5!{N4k!{Ne<CQ<D!{Nf<F!{N'6!{N'CO2S@7!{N'BO2S@8O6S@9!{N9<7O2S@:!uO&!{N~!{Nc!$%t,!#~tD!{NZL!{N&M!{Nz:!wz&!{N+7Q@8!{NeZQ<[!{Nd;!{N4q!{Nf]Q<^!{Ng`!{N'<!{N'FO2S@=!{N'EO2S@>O6S@?!{N:QO2S@@!uO&!{N~!{NdV!{NI\!{N^f!{N&g!{Nz!#~L$`!{N,=Q@>!{NetQ<u!{NdA!{N4w!{NfwQ<x!{Ngz!{N'B!{N'IO2S@C!{N'HO2S@DO6S@E!{N:kO2S@F!uO&!{N~!{Ndp!{NIv!{N]=1!%eu%2!{NzF!wz&!{N+CQ@D!{Nd=?Q=@!{NdG!{N4}!{Ne=BQ=C!{Nf=E!{N'H!{N'LO2S@I!{N'KO2S@JO6S@K!{N9=6O2S@L!uO&!{N~!{Nc!#{S,!#xSD!{NZK!{N&L!{NzL!wz&!{N+IQ@J!{Nd:yQ:{!{NdM!{N3?4!{NfTQ=U!{NgW!{N'N!{N'OO2S@O!{N'NO2S@PO6S@Q!{N98sO2S@R!uO&!{N~!{Nc!,3OI!#uV$!{NZ]!{N&^!{NzR!wz&!{N+OQ@P!{N$9IQ?nQ?wQ!#b$+!#d%%!#b$3!s>'!#b$2!s>'!#b$2!s>+!#b$1!s>+!#b$$yQ?>!'9,&!s>$!xmw!xVAqQ5w!$Z}N!#a`$<2Q<2!#a`p?~Q@0O8!s-%Q@5Q!#R<8{!#R<%SQ!#R<%l!|L~!|L\w!#R<Tq!|LT<3!#R<-<2!|Lw!w,$<F!w,&!#R</!wn%;Q!#N\8{!#N\%TQ!#N\%!wn~!wnc!#N\O!wnY!#N\+!wny!w,$<`!wn,!#N\+!wn%AQ!#J|8{!#J|%UQ!#J|%!wn~!wnc!#J|O!wnX!#J|,!wny!w,$<z!wn,!#J|+!wn%GQ!#GD8{!#GD%VQ!#GD%!wn~!wnb!#GDP!wnY!#GD+!wny!w,$=E!wn,!#GD+!wn%MQ!#Cd8{!#Cd%WQ!#Cd%!wn~!wnb!#CdP!wnY!#Cd+!wny!w,$=W!wn,!#Cd/oQ?v!#Cd+!$$M&!#Cd2!s>+!#Cd1!s>+!#Cd1!s>,!#Cd$yQ?A!';/&!s>$!#CL~!#CL7<<Q5w!$mbN!#CL%LQ<L!#CLp@5Q@6O8!s-%!#>\;<F!#>\%XQ!#>\$<7!|4~!|4[!#Bw$!#>\O!wI+!|4NM!#>\/L!|4w!w,$<`!w,&!#>\-!wn&!#>\9<F!#>\%Y!wn$w!wn~!wne!#>\N!wnY!#>\-!wnx!&m/$z!wn,!#>\'!wn&!#>\9<F!#>\%Z!wn$}!wn~!wnd!#>\O!wnZ!#>\,!wnx!w,$=E!wn,!#>\'!wn&!#>\9<F!#>\%[Q!#>\$!wn~!wnc!#>\O!wnZ!#>\,!wnx!w,$=W!wn,!#>\/pQ?u!#>\,!$?i%!#>\3!s>'!#>\2!s>'!#>\%yQ?D!'8%&!s>$!#>D~!#>D8VQ5w!$zrN!#>D%fQ<f!#>Dq;Q@<O8!s-%!#9T<`!#9T%\!#9T&Q!{t~!{t\\!#9TTV!{tUg!#9T/f!{tw\!#9T&Q!#9T3!wn%!#9T:`!#9T%]!#9T&!wn~!wnb!#9TP!wnY!#9T,!wnx]!#9T&Q!#9T3!wn%!#9T:`!#9T%^!#9T&!wn~!wnb!#9TP!wnY!#9T,!wnx^!#9T&Q!#9T6qQ?t!#9T,!$Q}%!#9T3!s>'!#9T%yQ?G!'/s&!s>$!#9<~!#9<8pQ5w!%&UN!#9<$=1Q=1!#9<qAQ@BO8!s-%!#4L<z!#4L%_!#4L&k!{\~!{\\v!#4LTp!{\T=2!#4L-=1!{\w_!#4L&k!#4L3!wn%!#4L:z!#4L%`!#4L&!wn~!wnb!#4LP!wnY!#4L+!wny`!#4L&k!#4L6rQ?s!#4L+!$_1&!#4L&yQ?J!&z]&!s>$!#44~!#447=;Q5w!%+cN!#44%KQ=K!#44qGQ@HO8!s-%!{D<=E!{D&a!{D&=6!{D~!{D[!#3_$!{DP!wI+!{DNL!{D0K!{Dwa!{D&!w,%!{D/?yQ?M!&lG&EQ?N!z{~!z{:9:Q5w!%%;N!z{&]Q=]!z{rMQ@N!&j'$!s$'Q?!+s#$?SQ?kg03LYS@bQ?M!$pk$!~`&@bQ?J!s8&!#@$$@bQ?G!s8&!#RP$@bQ?D!s8'QQ?F!s8$A!s8'7Q?C!s8$>!s8&;lQ?@Q@!27u%!s;'BQ?=f!%'$01=Q1YQ!+aT13Vf1O1O2O2O2Q2!'R@-!%rG$OQ1=Q!+am$df1Q!+W;2!$6h&=O2S@c!$6h&<O2S@dO6Q?{!tP03]Q>^!$9$-?}Q@cQ@dO6S@eO9!t}7!+F70!t}1!27t%!$z,AD!%3Z'S@ff1O4!28B%!ub:|g03MhS@g!sq6C!sq-h!tB+f1!v='<4O2!/jT%!v?'!$_F%Q?~Q@3!uY8!+-F1!uY;!u\0@fO3S@i!$|@8D!%5y'S@j!ugD<GQ!ub;!sl+k!tK1hO3S@lQ;nf1Q@gQ!v%9NO2O5!v'3!$-e$!$3M$!v'9!'o#0!v'>Q!uu%@jO3S@m!$~o8D!%8Y'S@n!v$Ea!v$;!sl,o!tH$l!tH$kO3S@pQ<9!u}&kQ!v3Dh!v3%!v53!#mN$!#r6$!v59!'Wj0!v5@!v&$@nO3S@q!%%S8D!%;F'S@r!v5E{!v5<!sl+s!tH$p!tH$oO3S@tQ<S!v#&oQ!vCQ=3!vC'!vE3!#YO$!#^7$!vE8!'@e1!vE@!v:$@rO3S@u!%+G8D!%>C'S@v!vED=F!vE<!sl+w!tH$t!tH$sO3S@xQ<m!v%&sQ!vS`M!vS,!vU3!#Jh$!#OP$!vU9!'-%0!vU@!vJ$@v!%AM:D!%AM'!vOEX!vO<!si&!t?$x!t?$w!t?$!uw&wQ!vWn_!vW/!vY3!#A5$!#Eu$O9Q9IQ?UQ?jg03O0S@yQ1=Q?T!&8X/A!&8X-@zg03ONS@{Q=q!#6N&1!%/u'fDQ2>O!-sN$=!%03+2S@|O6Q?UQ!0Bu+1S!0Bt2!%0`&!ty$>Q@|Q?7f0O6i2X1!#@H$X!t~$WQ?iQ!ty&V!ty&@zQ!ta&@!ta&2DfDQ2@!t[+2DO2S@}O6Q?W!tU&2D!tO/2D!tI,}Q?8f0O6!tD-YQ?h!u5'!%4~%!%:t$!u9-O!sh'p+04?Q?Xf@Q2FQ4K!&]2$Q2FQ2\!xx%O6!s|$[Q?g!s|3H!s|2!%2i/!t-,>Q?Zf@Q2H!t--H!t-3]Q?f!vJ'\!vJ4J!vJ&>@fDQ2J!vJ+>@O2S@~O6Q?]!tl&>@!tb/>@!vJ,~Q?9!vJ2_Q?e!tD'^!tD4O!yK+Q=lO1SA0fDQ2O!tL+A0!u5$!t:$Q?^QA0!&:K'A0!wx0R!tT+!&;z,A0Q2!/Yl'!,aC$1!s%~!s%q3g!-@R0!s$~!s$1!&?A0A!&f9+2RO!&?A/?:!x[2aQ?d!we&?;!we-!%9V%!zo,<Q?`f@Q2T!zo-T!zo3bQ?c!%:'$fBf1g03PRf1Q2\Q2\Q4mf0O5O2i2Y2Hr!t#$Y!s+$0g03Q]SA1!%:0,M!#Kh%!s;0J!#Kk%!s;0G!#Kn%!s;0D!#Kq%!s;0A!#Kt%!s;0>!#Kw%!s;-!#7<&BQ?=g03Rk!s@+O2Q?{Q@eg03T7SA2!0Q=$Q2d!#L%$Q@cO1Q!&73%C!&6~8>^Q5d!#V0~!#Qj@!&6m%|!#QjK!$Yu$5~!#U2p!$]w$5dO2e!#N0&O7O9!#K\$Q!vw0l!vw$1O1Q!&1S$2C!&1S8>e!vw~!vwFw!vwU<3!vwx{!vw'!%/q%7O9!$Xw%!vw/<7!vw$7O1Q!&'c$2C!&'c8>k!vw~!vwE!&'R%!vwQM!vww<F!vw'!$X+%!vw$;Q@?!vw1Q!vw$=O1Q!%}N$2C!%}N8>q!vw~!vwF\!vwVg!vwx`!vw'!$?W%!vw$AQ@E!vw1k!vw$CO1Q!%vl$2C!%vl8>w!vw~!vwFv!vwU=2!vwxz!vw'!$+2%!vw$GQ@K!vw0=6!vw$IO1Q!%oe$2C!%oe8>}!vw~!vwE!%oT%!vwQL!vww=E!vw'!#um%!vw$MQ@Q!vw08s!vw$OO1Q!%h9$2C!%h98?4!vw~!vwFS!vwV^!vwxW!vw'!#lX%7O9!'R@8!s$%i2Z4HDT!'b/$Zi2[3HDT!s3$[!s9%!s2Ai2\3Hms!s3$\!s+$Wi2]4__rc!s4$]!ui$\i2^4Hinv!s4$^!,Gz$n211100001012!s/$0!&es$Wi2_3Hf!#F`$_!sSE`2H!3'w$`!sRC!s+$!19M%n20!sL-123000i2a1e!u-$ai2b4Hsok!s4$bi2c3Hfb!s3$ci2d3Hv!s3%di2e5Hpin!uy%ei2f4Hsc!x5%fi2g4Hsc!v{%gi2h2C!045$h!0Sr+p!0SN$i2i3A0!yD%ii2j3A0!sk%ji2k3P2'!s3$ki2l2C!'iY$l!sp%i2m2C!t0%m!s+%i2n3C5!sq%ni2o3C7!/'6$oi2p3C6!#L9$pi2q3U2!s@%qi2r3U2!t@%ri2s3U2!sz%si2t3U1!zP%ti2u3U1!u:%ui2v2U!s?%vi2w2U!s>%wi2x2U!sq%xi2y4HIM!/+R$yi2z2UO!s2$zi2{4UPB!sN%{i2|4UST!sh%|i2}3US!s3%}i2~3FR!/,0$~i303PzfpB2130i313Pza!s3$1i323Pi!}'$32i335Pstr!v0$33i342PS!s2$4i353MO!s?%5i361!{T$36i373MZ!s>%7!s9'83_H9pB0138i393HG!z#$39i3:3_H!~-$3:!yf7!z`03;3_H7!sS$;!sSE<3_H6!sS$<!sSE=3_H5!sS$=!sSC!sF+0!ss;>3_H4!ss$>!sSE?3_H3!sS$?!sSE@3_H2!sS$@!sSEA3_H1!sS$A!uwEB3_H!s3$3B!sSEC2_H!sR$C!sR?2!sR$D3Hf!|q$3Di3E3HIN!s`$Ei3F4HOUT!s4$F!uDEG5H!zG%013G!tqEH3HPB!sS$H!sSEI3HHD!sS$I!sSEJ3HPV!sS$J!sSEK2HW!sR$K!sREL2HS!sR$L!sREM3Hsp!sS$M!sS=i3N2RF!wB$Ni3O2Ch!s2$Oi3P2Cp!s2$Pi3Q2Cw!s2$Qi3R3Hol!s}$Ri3S3Hao!s3$S!weET4Eout!sT$T!sTEU3Ein!sS$U!ubEV2Lh!sR$V!sREW2L!v5%W!sREX2Lw!sR$X!{+EY2HC!sR$Y!s+$?i3Z2MF!s2$Z!t8C!sL$@!sLH!}_F[3HR!tY%[!sSC!wNC!sl$B!sLHC!xBE\2Zs!sR$\!sxHO!v/HP!sLHQ!x/C!v{%i3]2MP!s2$]!w/E^2M!}E%^!tRH!#65E_3Hpb!sS$_!syHC!syE`3Har!sS$`!sSEa3Hsc!sS$a!sS'1!{X<b4El!08O$3bi3c3Eh!s3%c!xxEd3Ew!sS%d!sS=i3e3HS!#;@$ei3f3HRZ!s3$f!t/Eg2H!#8&$g!u>+0!u>;h3HDIpB213hi3i2P!#;X$ii3j2P!#<9$ji3k3P1!s?%ki3l3P1!t9$3li3m1E!s1$mi3n4reg!uN%no").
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
