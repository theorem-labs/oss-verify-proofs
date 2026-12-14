(* AU PORT (         , claim            ,            row D6A/DnmA6a_* MINE): 11-15 Both route,                          
   (                  ): port_r4 +            , retarget_r5 <Both DUA/AddrA.v         > <     DUAU/AddrAU.v
   54ffa5a9> +             (retarget: no change, 0 REVIEW lines).
                                                                                                           (replay guard   ).
   WALKS: deflate / flush_pending / crc32_z / crc32 are dis-EQUAL AU vs 11-15 Both (                                  ,
   24 of 24 functions EQUAL symbolic); so every f_deflate + off of the Both text is the AU offset (same size 14740).
   DATA CHECK: the only image data the text names are d_static_l_desc / d_static_d_desc / d_static_bl_desc, as
   ADDRESSES (deflate-state layout parameters, AU names); no image data value is a literal here; deflate's one
   rodata reference (deflate+0x124) is SAME CONTENT AU vs Both (                   ).
       (r16 decscan + relabel_au        + addr-audit): FRi / FRis and the image conjunct of the walk statement (2 of the first form) held the 11-15 image range and its shadow as DECIMAL
   literals (base, length) -> the AU image by name, exactly as the placed AU kit                (DKF, dkf_open,
   dkf_imgsh): rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) and rng RNG (shadow_of AddrAU.img_lo)
   (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo) (                 , counted edits). After them: decscan
   0 hits, addr-audit OK, and no 11-15 / AU img_hi literal by hand.
   SHORT QUALIFIERS: 2 one-component uses `B.x` whose base B has another module of that name (    
                , or the ASan twin of a not-yet-placed AU module) -> the full path of the module this text
   Requires (                         ).
   REVIEW-ZLIB lines: expected on this route (walks of dis-EQUAL zlib functions). The global zify division flag
   line is kept as the source has it (false, the same line as every placed AU D6A kit this text imports). *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                            1 border Require(s) re-pointed at the twin's D17b/ texts, 3 line(s) changed; nothing else differs *)
                   
(*                    (both;           's assignment                            ): deflate() on the BOTH image,
   HCRC_UPDATE(beg)'s checksum call from deflate()'s frame, crc32(strm->adler, pending_buf + beg, pending - beg)
   (call_crcN, on CkStmtF6a.crc32_run6aF) and the same call to crc32_z (call_crczN, on CkZF6a.crc32_z_run6aF: the
   both NAME / COMMENT loops call crc32_z, both-patched.dis l.101385 / l.101506 / l.101599 / l.101717 jal crc32_z), against the model's
   crc_pending X beg. What the both image changes: the image range (rng RNG 65536        ) and deflate()'s frame
   (256 bytes), as the laid Both/D6A/DGzA_7.call_crcPD (seat C's) at offset 0. Statements as the template's.
   Template D6A/DnmA6a_4.v (its comment follows). Kit: Both/D6A/DflA6a_1's preamble (                   ). *)
(*                    (ASan deflate() G3b, footprint form): HCRC_UPDATE(beg)'s call from deflate()'s frame, crc32(strm->adler, pending_buf + beg, pending - beg), on CkStmtF6a.crc32_run6aF (unit-d's DGzA_7.call_crcPD at offset beg: ck_facts_pbN over [PB + beg, PB + pending)), against the model's crc_pending X beg (call_crcN); the NAME and COMMENT loops make it at their heads and ends. Kit: DflA6a_1's (                 ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflStgA.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DnmA6a_4 () := KReplay.lz_vm "#$1JI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I!uf=Z!sD/!tt24list00C<!trZ4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DeflStgA9DEFL_FR6a!uL25Logic3and00C9!tGZ2E17BitsLib2BR!u6n6Segs6a8s6a_segs!z_>Z!z:I1!w|yFdC56Stdlib6ZArith6BinInt1Z3mulC!{5x>ds_lit_bufsize!uPyRZ!u3y9ds_window!t-y7ds_prev!t+}head!t+}strm!}b82eq00!wZ~_!yb$!t-x<ds_hash!t1%!|?;2l!sB=3sub!sC=ad!}==6of_natC!#9q;lengthC8!uoZ7CatExec6wbytes!#6J^:SymEx2Expr2zw!~5x8dsh_roml!#9coKBase6a;rom_local6a!u~_6MemRel5cell!vo`8DSLayout8p!#3z%K!xu;3nat!#9@-!sE71!|+l6ZIface7arr_len!s~xget!vZh6p!#6N$!srjhead!sr`Z!sr&;zsl_scalars!tkkstrm!tkh9zsl_input!|wn<DeflBlkApi6a:zsl_outA6a!#30w6RZmisc!t&x3CST!v6{5rod!#4,g9!s7$_o!x1p!uz-GDo!ttf6mappedC!#IT7notK!#N1B2!#4'r3arr!#?,x8cs!|b&!t,x:cs_out_!#Dk{<cs_avai!}n$!#LA?!#Ktx<region_facts!#B+<pow!#C&=!#9Kh=p_pending_buf!#6qg6zp!}c$!srg5zp_in!wKn:!wK&A6a6dka_frK!#T>;!xky;BR_st_fram!#H534Znat5Nat2Z9is_nonneg!xr<>pow_po!sN'!#Ks74True00!sj<:pow!sf&K!#L[:1!#Z#;:comparison!t2>7!sL%eK!#Zn@2I4!sg&9micromega:ZM!s1';!s|%!wM$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!ulB1!sr66VarMap1t03!sD@!vP7!sD,!vB75Tauto8GFormula08I!uiC7!sQ'0C!su;5eKind!#`<<uni!t\?4kind!u~8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op205!spE!#Ku<!ur%!t[F4!t[I3!wK<8B!uq&C!zZ@CZ!sT$Checker_sou!x$?bool!#hd-!sF81!t@A=!t@0C!zp<4find!vGE3!#T=xapart_ij!tn6;ZifyClasses;rew_iff_rev!#Cq2Peano2lt!siB5mkrelI!#R??0!#8g=6inj_lt!~w@1!#XL_FillWinMem5!v5$!u_,5Lists7ListDef3nth!yR=pro!#iI^3D6S@!#Jn,_free:zr_!#Ar$sK!tGA1!#IIeAcells_write_other!#4RE5!sJF3!{ME!#3|E7!#39H!#6WF6!#co8or!#7]7!#;Z75!sOK7!#DGgA!#Vs,!#B&%!s}g8zsl_SIZE!#O-78eq_ind_r!sD86!sD%!#d/<to_na!#MJy9!#MJ$p!#HFaTreesRodBtrees_rod_clear_wr!#HSn!t5'6a3R!#Uz`7RomRead<wr_ok_!#fzd!sw':!sw%reflC!#}O?;bv_unsigned!#JOxrom!sM%!#YEg@!s7$_out!vLf!sz&>!sz,!vO$!ttfsub_franges_here!szf:in!sy'!#^3z7zrh_img!#6rE2!#6r75False!#;~a3DS68ds6!#4x$!#<po3ZRFC>!v[l8DnmA6a_43FXG4Walk=!zS%!#n}$D!xdf=!#`#$!{S'!#se[StoreOk<!tn&grows".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CkStmtF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CkZF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_1.
Import DflA6a_1.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (zp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zs_ptrs) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (K : Z).
Local Abbreviation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p).
Local Abbreviation PV := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p).
Local Abbreviation HD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p).
Local Abbreviation PB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p).
Local Abbreviation strm := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p).
Local Abbreviation INP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zp_in zp).
Local Abbreviation OUTB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zp_out zp).
Local Abbreviation ws := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size ds).
Local Abbreviation hs := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_size ds).
Local Abbreviation lbs := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lit_bufsize ds).
Local Abbreviation PBL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lit_bufsize ds * 4).
Local Abbreviation OLEN0 := (Z.of_nat (length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_out_rev (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds)))).
Local Abbreviation AV0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds)).
Local Abbreviation SP := (sp - 256).
Local Abbreviation FR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.DEFL_FR6a.
Hypothesis HA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitF6a.DKF RNG K S sp p zp ds.
Let HH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DKH ROM mem S p zp ds flush ra sp K FR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF6a S p zp ds sp K FR).
Let HL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflBlkApi6a.ZRH6a K mem S sp p zp ds := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.DWF ds := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
Lemma FRf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - K) K.
Proof using HF. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo).
Proof using HF. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRis : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo).
Proof using HF. exact (dkf_imgsh _ _ _ _ _ _ _ HF). Qed.
Lemma FRs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG PB PBL.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG strm 112.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRsd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using HF HH.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRpd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof using HF HWF.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof using HF HH.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & Hz & _). unfold zsl_SIZE in Hz.
  exact (wsr_divK RNG strm 112 ltac:(lia) ltac:(lia) H).
Qed.

Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  Z.div_mod_to_equations; lia.
Local Ltac acc_by H := eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p] => eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p] => eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | context [S] => eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      | _ => eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ FRis); [reflexivity | lia | div_lia0]
      end
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p] => acc_by FRz
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p] => acc_by FRp
      | context [S] => acc_by FRs
      | _ => first [acc_by FRi | acc_by FRis]
      end
  end.

(** * AF across a store into the walk's own frame [sp - FR, sp) *)
Lemma AF_wbytes_topD : forall (m : word -> option byte) (b : Z) bs,
  AF m -> sp - FR <= b -> b + Z.of_nat (length bs) <= sp -> AF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw b) bs).
Proof using HL.
  intros m b bs HAF Hb0 Hb1. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO in HHI.
  apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO. unfold DEFL_FR6a in *. lia.
  - intros x [Hx|[]] Hi. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
    unfold ZRF. cbn [in_franges]. left. unfold DEFL_FR6a in *. lia.
Qed.

(* a spill read whose value is a shadow address: its bound goes through the division *)
Local Ltac spill_rd :=
  lazymatch goal with
  | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn sg m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) n = Some (Z_to_le_bytes n _) |- _ =>
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.symex_read_le; [exact H |];
          rewrite Z.mod_small; [reflexivity |];
          repeat match goal with H' : context [_ / 2 ^ 3] |- _ => clear H' end;
          change (2 ^ 3) with 8; Z.div_mod_to_equations; lia
      end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia); repeat (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?rs ?r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _ |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?rs ?r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?rs ?r = ?w |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia]
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
            | symexF_acc
            | spill_rd ].

(* the value variables 32 .. 35 every run carries: S, SP, flush, strm *)
Definition dfVBA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (35%nat, 2 ^ 63)].

Local Ltac run_cfg C0 pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dfVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in C0 in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs ?pc ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Lemma cell_write_same_eqD : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw b) (Z_to_le_bytes w v')) a w v.
Proof using . intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

(* a stored value against the frame fact's: arithmetic, the alignment of S, the six flush values *)
Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_1.land7_4D by lia; reflexivity
        | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DflA6a_1.mod8_offD by assumption; reflexivity
        | repeat (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | let E := fresh "E" in
          assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5)
            by (pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH); lia);
          destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E; reflexivity
        | apply bv_eq; vm_compute; reflexivity ].

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_offD : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 256) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 256)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 256 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (B + c1)) bs) (B + c2) w2 v.
Proof using .
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0D : forall M (B c2 : Z) (w2 : nat) bs v,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 256) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 256)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 256 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw B) bs) (B + c2) w2 v.
Proof using .
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offD; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqD; [reflexivity | val_eq | lia | cbn; lia]
                | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqD; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 256, HB1 : sp - 256 + 256 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offD; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0D; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

(* the base memory's change across a run's own-frame stores *)
Local Ltac own_agree :=
  repeat (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_wbytes; [| lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia
                                 | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; lia]);
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_refl.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.apart, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflBlkApi6_free.zr_regions in H; cbn [nth fst snd] in H; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in H.

Lemma wbytes_localD : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m a bs x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m' a bs x.
Proof using .
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a's DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_top2D : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs) X.
Proof using HL.
  ltac2:(KReplay.run1z (kr_t_DnmA6a_4 ()) [] "#'n9p%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]g004CS1=g004aS1>Q1:O1g005AS1?p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg006YS1@f4f3f2O<g0087S1Ag008RS1Bg009YS1Cg00;4S1DQ!uQ7;RS1E!s7'E!s%7!sA+!ux&FO1!s$3S1G!s;7HQ!tC7!su'GO1S1I!s\5J!s\:EQ!sT7Kg00<7!vD>O6S1L!vj1g00=OS1Mg00=lS1N!sW$O1!tF$!xN$OO2S1Pf4f3O;Q!vo$?QS1Q!w^JQ1@f5f4g00@iS1Rf3!xH$BIS1S!s2&CgS1T!s2&EES1Uf3O1O?!t9%FcS1VQ!y1$G=S1Wf3O1Q1W!ts&O3Q1AQ!sG'H]S1X!sG%X!sG-VQ1=Q1N!s?%!uU'O3O2O2O2g00J@S1Yg00J\S1Z!u-$Q1@O2S1[f3O2Q!sB$K9S1\!u<$KVS1]g00L6S1^Q1:f3O2O1O2!s_$O2Q!zoLQ1@g00LVS1_f8g00M^S1`f5O1f4O3Q1_f7Q!s6,f6O<!|E%!s+%f0Q1BQ1CQ1HQ1JQ1KQ!xE3Q1Pf6f5!wy$Q!wtP8f7Q1Rf6O1Q1S!s,%T!s,%Uf6!w`&!vt'W!s?%!wV6Q1X!sB%!wQ76!wQ7!twT9f8Q1Rf7!tw%!s,$T!s,%Uf7!tw47!tw>7!tw;7!tw5Q1YQ1[f7!s0&\f8Q1]Q!xz%7!xz]Q1_f<Q1`f9O1f8!xp%;!s6-f:!xp5!vKO;f:Q1Rf9!vK%!s,$T!s,%Uf9!vK4:!vK>:!vK;:!vK<:!vK+;!vK,:!vK0g00Nh!uFC5flushp,2ra!uS/p,2HHO<g00PF!si%O1f4!v>Q@f?Q1Rf>!v>%!s,$T!s,%Uf>!#4>+QfS1aQ1Cf@g00RoS1bp,1pO!#6,$!#4r$T=S1cg00T\S1d!s8$U;S1e!vC$Rf?O1!uc$VSS1f!s:/O7!w+$!t'+WkS1g!t'-2!#9j'hQ1c!s%$d!s6%iQ!t+&S!sp%Q!t#&S!t#9Y7S1j!t#'hQ!se,T!se1T!se-g00ZCS1k!sj'[TS1l!sj%!vn&1SQ1U!sX$6!sV%\`S1m!sV$!sH$!sD'4!sD%]oS1n!sA23!sA%_RS1o!x$NAf@!sh'<g00`nS!sQ$ds!vy&!v#&!uG&!sQ'5!#3{$!#4%&!}`RBQ1`f?O1f>!}`%A!s6-f@O<f0!w7&BQ!y83!x$'!w<'RfA!w</!s5&!w{/CQ!xw,!wv/SfB!x]1B!s`6!xX:!s`0T!s`0k!s`&!xN7B!xN&Q!xI%C!x-+B!xI&Q1n!s<2!#3C$!x?ODfC!sc'<Q!x:-B!x:%!s,$!u%$!sL'!x:2!ut'D!vV<C!vV1C!vV3D!vV<!s`0T!s`0k!s`&!vV7C!vV1D!v@+C!vV-!s<1!vVUEfD!sc'!vV0C!vV%!s,$!u%$!sL'5!{h^FQ1`fCO1fB!{h%E!s6-fD!{h-F!wL<E!wL1E!wL3G!wL<F!wL1F!wL3G!wL9F!wL1G!w6+F!wL-!s<1!wLUHfG!sc'!wL0F!wL%!s,$!u%$!sL'5!zz7H!ur<G!ur1G!ur3H!ur9G!ur1H!u\+G!ur-!s<1!urUIfH!sc'!ur0G!ur%!s,$!u%$!sL'5!z>\JQ1`fGO1fF!z>%I!s6-fH!z>-J!vh<I!vh1I!vh3K!vh9J!vh1K!vR+J!vh-!s<1!vhULfK!sc'!vh0J!vh%!s,$T!s,%!sL%5!yZ0!u6$L!u69K!u61L!tx+K!u6-!s<1!u6UMfL!sc'!u60K!u6%!s,$T!s,%!sL%5!xvZNQ1`fKO1fJ!xv%M!s6-fL!xv%!v+$N!v+9M!v+1O!un+N!v+-!s<1!v+UPfO!sc'!v+0N!v+%!s,$T!s,%!sL%5!x:-!tf$P!tP+O!tf-!s<1!tfUQfP!sc'!tf0O!tf%!s,$T!s,%!sL%5!wjXRQ1`fOO1fN!wj%Q!s6-fP!wj%!u\$R!uF+Q!u\-S!s<+R!u\XTfS!sc'!u\0R!u\%!s,$T!s,%!sL%5!wB+nfT!tK+S!tKXUfT!sc'!tK0S!tK%!s,$T!s,%!sL%5!w#VVQ1`fSO1fR!w#%U!s6-fT!w#%nfV!uA+U!uAXXfWQ1UfV!uA3V!uA%!s,$T!s,%!sL%5!vd&!t3OYfXQ1UfW!t33W!t3%!s,$T!s,%!sL%5!vLTZQ1`fWO1fV!vL%Y!s6-fX!vL%!u%O[fZQ1UfY!u%%Ag00bGS1qf[O1Q1A!so%!s3&g00ceS1rg00e2S1s!t{CUfZO1O8f\f[O!#M5%fKS1tf[Q!#]B%p,1KO2S1u!s/$3Q19g00gUS1vQ1VQ1;!u8%f0O1g00gnS1wQ!#e]$xO3O1S1yQ!sP'f]f1O1Q!s?%!#Vc$i201xpB1120!#4?&!wX,!uH$S!s,%T!s,%Uf[!wXX^Q1`f[O1fZ!wX%]!s6-f\!#XG&f0Q1qf]!vt/^!s3$Q1rQ!vjG]!vj$_f^!{c&tf^Q!vW-Q!v'/`!v'4!u~1!tP'_!tPP^!tP$`f_!tP+_!tP<a!tP>!wN/!tP$S!s,%T!s,%Uf_!wNXbQ1`f_O1!v@%_fa!s6-f`!wN,!ur&a!urPa!ur$cfb!ur+b!ur<d!ur@!tALb!tA$dfc!tA+c!tA<e!tA<!w3/c!w3%!s,$T!s,%Ufc!w3XfQ1`fcO1!v/%_fe!s6-fd!{[/!ucId!uc$ffe!uc+f!uc<h!uc>!sa$g!sa<i!sa:!vD/g!vD%!s,$T!s,%Ufg!vDXjQ1`fgO1ff!vD%i!s6-fh!vD/tfi!u'<l!u'Fj!u'%!s,$T!s,%UfjO1O5f!sN0k!sN%!s,$T!s,%Ufk!uS%!#dU'!#Zz&l!#K&$MQ1h!#e#,2S1z!wl&!sU/S!sU'!#eP7!#K}&!sJ&X!sJ2g00hPS1{g00idS1|Q1U!sQ$1Q!s2$!sT'1S1}!s}0\!#eh&=g00kCS1~!s`+O2O1S20g00ldS21!s>+S2!}=$!s`,Q!s[$!t1+O2S23O1S24Q!s\$!tJ,25O2S26!tO&Yg00nGS27Q!sw%YQ24Q!#6a&!#J-YoQ1`flO1fk!yF%n!s6-fm!#=s$!wi1n!vn%!wW9o!wWFo!wW9Q1{!wA%!sG$1Q!w><!v\%!sL%!w9%8!vV%!s9%S29O2Q!vS,Q27Q!s9$!vN&8!vN1!u94p!u9Fp!u9Cp!u9Hp!u9,:!u9&!s9$S2;!u95;!u9,:!x_^sQ1`fpO1fo!x_%r!s6-fq!x_5Sfr!v/Fs!v/Cs!v/Hs!v/,<!v/&!{o&=!v/5=!v/,<!x@>Tft!tkCt!tkHt!tk,>!tk&!s9$S2?!tk5?!tk,>!wr\wQ1`ftO1fs!wr%v!s6-fu!wr5Tfv!uaCw!uaHw!ua,@!ua&!s9$S2A!ua5A!ua,@!wL3!tE'x!tEHx!tE,B!tE&!s9$S2C!tE5C!tE,B!v~Z{Q1`fxO1fw!v~%z!s6-fy!v~+!u;'z!u;H{!u;,D!u;&!s9$S2E!u;5E!u;,D!z~4!t%4|!t%,F!t%&!s9$S2G!t%5G!t%,F!v<Wp+01@Q1`f|O1f{!v?%~!s6-f}!z?/!tz4~!tz'!tw&!s6&!tt31Q1U!t8$!sE&!u$%!#;o1!sF,!s&$2!sf6A!sfBA!sf,!v#WDQ1`!sm&!t\%3!s?&C!s?4p+01B!v9%!tq1C!tqBD!tq,g00ne!tsC!#}t@!vB$AQ1Yp,1K!sF$O2S2H!s7$2spg010GS2IQ1hQ1D!$6v3!#|%$2JO1S2K!s2%LO1S2MO2S2NO2S2OO2S2P!t4+Q27p,1S!uU%1\p,1S!$6I3E!s+1!$80'!t;&QO1S2R!u{$!s$32Q2NO2O2S2S!t@%g010dS2TQ27!#y$'O2S2U!tM%!#y<,zO2S2V!sf$S2WO2S2X!u'/!#p|'O2S2Y!sd'g!sd0Z!sd&[O2S2\!sd1j!sd,]!sd'!#j^'!#FE$!#73'2S2^O2S2_!sv&`O2S2a!sv/g011@S2!uG+!sx&!s7'Q1PO2S2c!v++d!t[1l!t[,e!t['!s:&!wS32J!v},S2f!w$&S2gO2S2h!tb22SS2i!z9$!t'%j!tf'!s;'Q26O2S2k!sk&lO2S2m!sh/3_S2n!sh-oQ2T!sh$!s;'!#:a&}O2S2p!t]+qO2S2rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2y!~s%2PQ2y!~>WI!}}&F!}}%E!~>+H!s?4p+01G!~>$!t<&AQ2SQ2x!tEWM!t+&J!t+%I!tE+L!s?4p+01K!tE%!t<%AQ2XQ2w!tEWQ!t+&N!t+%M!tE+P!s?4p+01O!tE%!t<%AQ2\Q2v!tEWU!t+&R!t+%Q!tE+T!s?4p+01S!tE%!t<%AQ2aQ2u!tEWY!t+&V!t+%U!tE+X!s?4p+01W!tE%!t<%AQ2dQ2t!tEW]!t+&Z!t+%Y!tE+\!s?4p+01[!tE%!t<%AQ2hQ2s!tEWa!t+&^!t+%]!tE+`!s?4p+01_!tE%!t<%AQ2mQ2r!tEWe!t+&b!t+%a!tE+d!s?4p+01c!tE%mQ2rg014j!#;2]AO<Q2T!s3$1KO2g016GS2z!$C7E!tp&h!tp&f!tp%eO3S2{p+01g!$CTS!#6b'7!#6X&|!t3&i!t36}Q2{Q1R!t9%1Q1S!s0+T!s0+U!s0&O?S2~!t\$!#BN$W!sH+!$>u8!sE+!$>x5!sB+!$>{0S30!v]%b!wTX2|p,2HH!vp$!t0$!ue$!uc$p+01ag018CS31!#A,2g!#=x$S32O1S33!#:j&]Q32!s>%4Q!s[&:!v_%2S35O1S36!sQ-!s7$7O2S38Q31Q23O1S39!sG&24O2S3:g018hS3;Q1hQ2MO2S3!yO$27Q1hO2S3=!sU'MO2!s?&2NO2!#^>$S3>!s/'?!tF'!s\$@g019PS3Ag019lS3B!t,%f1O3pB0000i212HapB0121S3CQ3@Q3!#F='!t-+pB1!sF$Df1g01:PS3Eg01:jg01;P!t<'O2Q3=eS3FO1S3GQ3>!vg$=Q1=g01<1S3Hg01<QS3Ig01==S3Jg01=iS3K!sI%>RS3L!sW$iO2S3MQ!s?$Q!s:&!$@p%2S3N!s9'dO2S3OO3S3PO3S3Qg01?;S3R!y>$?gS3SQ3IO1O3S3TQ1>!s3$g01@GS3U!tA%@eS3VQ1=f!yw$Wf1Q!s5%3O2S3XO4S3Yg01ACS3ZQ1=!sd$AaS3[g01BES3\!s;'C0S3]g01COS3^Q3^g01CoS3_g01DOS3`Q!sQ&Q3]Q!sG$Q!sB$E3S3a!tX%E^S3bQ1=Q2|O2S3cg01FAS3dg01FhS3!#?e$!#Ed%2S3fO4g01GKS3gO7S3hQ1wQ3^O1Q3[!t:7Q!tQ9Q!tL'GkS3i!w3$!t7%!uv$jQ3cO3S3kg01HNS3l!sD'E!tU+mO4Q3gO7!tM,!t6>Q!t1&jQ3fO3S3nQ3lQ!si+S3oO8O8g01I5!sj,_O2S3pg01IWf0f2Q!z6$JIS3qg01JiS3rO2Q1VQ!s6$KIf0f!zE$rO!vX$L5!vp$7f1O3O4S3si224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!|,$5i264__x2!s4$6i274__x3!s4$7!{Q+!}Q$|f!#GD&Zf1!x@$!$V;%Q1Zf!s2$f4!|i-!|o'5!s+$6!s+$7f0p+01m!#M6'f7p+01bO5i287__arith!tt$8i296__sat5!s6$9i2:!s6%4!s6$:!s<';5cstr1!s5$;i2<!s5$0!s5$<i2=4cstr!s4$=!tx$u!#4~%eQ33Q34Q36Q38Q39Q3:Q3<Q3?Q3CQ3DQ!~I1Q!}'&!|~'Q3YQ!|K&!zZZLTS3t!yO0u!yO2v!z=,vO8Q3pQ3s!xP%!xD%!x;%!x3%!x'%!w{3!$QE$0f!{;$wf!#i6%1\f1f2!x'%S3x!wp>,2sp!#S:&:p+01lO2O1S3y!x2%+01aO!wT%8!wT%!w`/!wW%!wN%!wF%OCQ2zQ2~Q30Q2z!$:Y$Q2{!$J\D!#:P&!$J_+!s8+!$B&,!sq$!$Be8!sg4!s8,O7S3z!sj1!$<98!sj4T!sj0{!sj$k!sj'!$7,5!sU'6S3|!sS$m!sS%!sJ$!sF-4S3}!sF$n!sC63S3!#?x$!$+'K2|Q!#A'%!sk+<S4!#s4-!s=&!#ABA5S41O2S42O2S43O2S44O2S45O2S46O2g01M7S47!#@U^Q1dQ1ig01NUS48g01O@S49!s<%O2Q3=g01OXS4:g01P=S4;Q1=Q49Q1]Q2Tg01P\S4<Q1dQ27Q3EQ1=Q27O2S4=!x6$h!s:&1hO2S4>O<!~`H!~W2g01Q>S4?!~7&!~a'!#8n?b!tX,@Q3d!s7&!tU%A!#9a&!~=:Q3=f0!|qN4Q48!v1$i!$Y7&!s%2iO1S4BO1S4CO1S4DO1S4EO1S4FO1S4GO1S4H!#Bi$!#];+4O1S4IO1S4JO2S4KQ4:Q!wC1Q4<!w&&4>Q4HQ4J!w3&!sX%L!w3YQ!w-P4A!v{,!tE%M!v{C4K!v{QO@g01Q\S4Ng01RiS4Og01S!yl%=O2S4PQ1dg01Se!#;#$1S!{J'!{j-O6S4Qg01U>S4R!sa%Q27Q27O4S4SO4S4TQ4OQ4PQ1iQ4QQ4SO4!|n$U^S4UQ1Cp!#LI$!#64Fh!#643!s8$p!#JI/VQ!#J?4h!#J?%4VO1S4W!#Il+!s7%XO2S4Y!#JB/gO2S4ZO1S4[!sT-Z!sl%\!xay!|X&D!#C@&4]Q3lQ4]!xfC1Y!vT,!sc'!xxCS4^!x{/S4_Q4WQ4YQ4[Q!uV=p-0Q!#>}6VQ1=f!u%$`!#?/Ag01W3S4a!#?KSQ!#3t%j!v+&g01WWS4b!sX7f3O6S4c!#FqJ4@Q3l!t$,S4d!#@/Bi2>4__p!#EJ$!v4'1A!#OY$f0O2!#E2&27!v5%e!#?~3>f0Q2W!{^+fNO3!wxA!wu/!wrC;!#5E&7O1S4fO2S4gQ!#QT'4f!#QT+IQ1h!s7$S4h!#Q_'4i!s/'j!#Pz%!#QJ$4f!#QJ+!#QD%4k!#QD/!sk,!#QD%4lQ3GQ4if4Q3FO1S4m!y],!s%%!#O]+Q3U!s7$!s+%Xf2!|M'O4f!|Y+O4S4n!#F+B!yv:!yD:5O6S4o!}RB!#F\%g01X;S4pQ!#7I%!#4L$4O2S4qO3S4rO3Q3lg01X^S4s!sL&11Q2LO1O3S4t!y{&O7S4u!#Ow^Q3fg01YAS4vQ4r!#OIP!#Hx&!u=&]Q3fO3O3S4wQ3lQ!u,,8O3S4x!{}+yO8!#I0N!|'1!s%%Af3!#I>&!#oB$f!#zP$!#nL%4z!#\P$f!$7#%f3O2S4{O!s['!s=%!#5:$f!$t]$!z00!#Iq7!|},U!#^%+!#9N-2!#wz%!}A'QfrO6!}C%i2?!#Ne$7!s6$?!}S5i2@!sH%!sX%@!sN-!}iPG!{~4HQ3IQ3J!#YX/4BO2S4|Q3QO3Q3RO2Q!#Y6+4}!|W9!s+%Wf3!|]-!s2/!sU8X!sU;S4~!s5/O4!#PH^Q3cQ3d!#WY,5O1O2S50!{64!~FP!tA@50Q!#Xt+5O2S51!t<'4o!tAE!#Y3E51Q3c!~f$!#9K+!s}+4dO8!|VWS52!y50!#Wi$2O2S5!$%C%f3!s5%4f4!#Wn'3!#]A$55!#S5&27!|b$56!|B2!|H>S57f0Q2O!#X4'p+01nf8fVp+01cO!|%%!#:VGS58!{nB4gQ4jQ4kQ!#9/&Q!#9$FWf1Q4~!zJE!#8f:!#8KB!yC$4IO2S59Q3lQ!#7m,!yFauQ3lQ59!#7eP!s[$!#7>'!ycY:!#7>6f!#7/&Q3x!#6p&f3!#6cMS5;f0Q2H!#Yb320O2O1p+021fYp+01e!#6`&!s+$?!yS:!#6L;S5<!y_B!uR,!s%-!#6R8EO2S5=!s:1DO2S5>!s:1CO2S5?!s:'MQ3NO3S5@O3O3S5AO3S5B!#7:%!t51!t&+4|Q3OO3S5C!#7d45DO3!#7f8VQ1=f4O2S5Ef2!sA67O2S5Ff7!#7J,5Gf5!#7J-!#82'!s:&f3!sh06O2S5H!sh/O4S5IO4S5J!#IFDYhS5K!{bV!#?l$!#iH,2RO2S5L!#7B&2Q4I!#8]$MO3S5NQ5M!#6S1S5O!#@xP!#C7'FO2S5PO3S5QO3S5R!}=$N!#Bz+5S!~6acQ3dQ5!#T`&S5T!#CqaQ4vQ5Q!#;\I!v1GmQ4qO3S5U!up$L!tw+V!#;FfL!#;F+!#g#'5W!t$+!yDW!#Eq$!#o2+!#=y@U!y=2X!#5}$S5Y!#<kRi2A4__x!s@%Ai2B4__x!sH%Bi2C4__x!sP%Ci2D4__x!#6`$!#4-8g01ZLS5Z!#6Z$Q1Zf5!}2%[f6O2f0!#iH'!#GC&4O2O2Q5[O2O2S5\!#>3%!~O$]!#GP%3!sQ&!sn$^!#GP'!t#&_f8O2S5`!#>M%9!#>M%a!sD%bQ!tZ'f5!#H$-6O2O2!%@~,7f8O2f5O2S5c!#8W3!#?+HA!s+$B!s+$C!s+$Df0!#?8'!#Hf,!#kU%!#[>/n!#Hn06f7fnp+01ap+01bO<!#9@,!#^,<@i2E1A!s3$EQ2zQ3zQ46Q!#fad4B!#c'&dQ4B!#S`'!#bK%!$??$5dO2S5e!#bH9dQ27Q4=Q4BQ5d!#bH%!sX%f!#bH~!#bH'!#fE,!tE%g!|t+!#\`95e!#fEW4BQ!#ee&5d!#c\$5h!v39!v&%5f!#eU%!#eJ~!#eJ+5gQ3dQ!#e?D5h!#e?RQ4NQ!#d7'4B!#d7+Q!#d2-!#rM<h!#rM3!#d$5R!#PrF!#hddlQ!#lVD1Y!u;$h!#bgD!vH/S5i!#bd]!#bZC!#Iu;dQ!#ac/!#a6D!#Gl&j!#a1+!#Mr$!#a1&!#a#6S5kf0Q2[!xV+fJ!#a&m!#MOG!#F}1!$14%g01ZfS5l!s1%[O!sT$hO2S5mQ3NO3Q3OO3!#F05n!wA,!#_xDu!#A8e4q!#M?P!#D+4!#]~$5o!#MX/S5p!#]pc!#]P+f3!#]E,4{!#MTOqf0Q2Y!#]<4S!#]<,!yS'Mfn!#MZ`Q58Q!#M]g!#LN'!#MG'!yb$Q5mQ5?O3Q!#M9$!yW'5DO3S5r!yR+!#K%CQ!#H[D!#H-hP!x~+s!t?D!#GNC!#Fna!za%!#Fn+!#FA+t!#\-WA!#F1$!#F%$!#Ey=Q5\Q!#E2+f6O3Q5`Q!#DX05^!#DL%!#D<nS5u!#D?GS!#D?,g!#D?,j!#D?T!s-$!#D:${Q45!#D:fC!#D:,C!#D:+OO2S5v!#D,BCQ1O!$'\&!sX$w!#D,~!#D,6!tE%x!#A6Cv!#D,XC!#D,'1O!#D,%y!#D,9!v&$5w!#D,~!#D,4x!#D,Iy!#D,`C!#D,9!$6h<h!$6h3!#D,5NQ!#AuHQ5jQ!#?q$`!tB+fF!#?q~!#?q5!#>{,!#]h-!#]6&2Q3X!#xD0!#fYy!#[A$!#fNM!#8j,!#>uXQ!#=|$]!$Rv+!xY/!#=|&!w^'Ifj!#=|~!#=|>!#=:,!#s#5VQ1=!#Ui$zf4!#bY-{!#c''5G!#b10f1Q5I!x8E!#;u9!#`zT51!#?\$!#`i/!#?1~!#?1+1!#F#2!#=Mm!#;o1X!#;o9T!#;o,j!#;o,f!#;o_|Q44!#;ofE!#;o,E!#Y'/FO1S5|O2S5}!#;wBEQ5|!#X~&!sX$~!#X~~!#X~7|O2S60!#9$C}!#;wXE!#X~+|!#;w$61!#;w9!v&$5~!#;w~!#;w360!#;wH61!#;w`E!$>7/\8!#;y+!$Jw9h!$ci$!#;b+J!$KS$!s\DO6e!#<1Pg!st+f>!#<1O2ee!#<5_!#XLlc!#6VI!$I0%fO2O3S62!#;~;!yH@2!#zZ1!#Y^F!#Y['f1!#j>'2fO2S63!#zN&!$Tw%!s=$!$9;2!$;v,e!wt,A!wt0!#<ET1!$zz/g01]OS64O2S65!tO$eQ58!#[[$!zH$!s7$<!s\%!s7$Q37O2S66!sS&!#=6O!#T-'5A!#yg8>Q!#yY5O3S67!#BTB!#=O${!#y54X!#=O[!ytG!$bv-2Q2QO1S68O2S69Q5MO3S6:!#xL4!z$G6:!#>7~!#>7/!u?%fQ3mO3S6;!tL$!$'_4!t$W!v;$69!#vS+f!#?D3!w@V!v?%!sr,!sSA;!wA0!#W2$!#@^\Q!#EA2!#ui,3f!|T$<f4!#ui+63Q6<!$>#$TQ2|f5!~Q+!sT&=!s9+Zf6!$ec$4O2!#W[+4!~x$!sK'5_!#vX$!#W\X!#B\-!#BR'l!#B@+!#B>,9!#3i,!#8Y<!tt%65!#3/%!s3$6!%/q,O2eO>!sR$!#Bb$}Q43!#BbfG!#Bb,G!#Bb/5O1S6>O2S6?!#BbBGQ6>!#Bb%!sX%@!#Bb~!#Bb6!tE%!#nQC6?!#BbXG!#Bb'6>!#Bb%B!#Bb9!v&$6@!#Bb~!#Bb4A!#BbIB!#Bb`G!#Bb/^]Q1{Q1}!s+$aQ1C!%#J%j!%#J%!#B_&O3!%5v-!$Z96f0O2S6C!#X'$!s3%DO7i2F1!$zO$Fg01_;!%F@'!#C-&1S6E!tK+!tH%!t7=6CQ6DO!#40$Fp+01FQ1}f\O6!se,i!se>2p!#Yq&}O2S6FO7!#ZU+j!s^A6!t=$!%#s$f0!$\H5i!$\H%6GO1S6HQ!$[r'6G!s>%I!$\E/hO2S6JO1S6K!sQ-J!sQ%LQ!$Z30Q6HQ6IQ6KQ6L!#FHDq!u@,f:!#FIO!t5A!#[TC!$[T3!$Br,!#VU'6M!#F]Z!$Tb84O6!#<dAu!|f$!#F_54y!#;=M!#^4-Af2Q2TQ3w!#F42!$0I,2!$QK4!#:%0>f0Q2oQ2p!wu-=!$s~/!#FJT!y>H2Q!$I>6of9fWp+01d!$I>N!yIYQ5:Q!$DO;1!$DO&2fZp+01f!#^ua!tpA1!#^l3!#H%95E!$\u1!$A~9!sS%H!#HF-f6!#HR-!#HM~!#HM$!$Ap+E!$Ap&6NO3S6OQ6N!#HJO!$K$$6O!#HJK!stAcQ3dQ6N!#Fs3Y!#_7bQ!x55!#E`-4f5O2S6P!s,%Q!#Ec&3wQ6P!#Ec,6!~$+!sW$!s6+Zf7!#E`$5!#E`0!~L-5O2!sW-\f6f7O2S6R!#Eu^!s+$C!#aY/!%$B,mO2O1S6!#vD$!#3L07f8p+01bp+01cO:!|L-!#aQ=i2G2Zi!s4$GQ6E!#<C$m!#>O+!%>s&g!#>O$fO3S6!&0/'!#:p$1O4e!sg$!#F\$~Q42!#F\fF!#F\,F!#F\-2JO1S6UO2S6V!#F\BFQ6U!#F\&!sX$W!#F\~!#F\7!tE$X!#CeCV!#F\XF!#F\+U!#F\%Y!#F\9!v&$6W!#F\~!#F\4X!#F\IY!#F\`F!#w98!%Ut+!#Cb24X!v>$O!$5J$_W!&0=$1`7!#C^-Q27O4i2H1ipB012Hp!#br/BQ!$v3H!#C%+l!t_,!#C%Q!#wWd!s%%!$gJ@!#;8&!#:c,S6Z!#:r/!#;S6!sd0z!sd1[!sd05!#<,15Q3X!#;cH!#DLP7O6S6\!#dFJ!s/%!#<%$6O2Q50O3S6]O3S6^Q!$`|m!$y^%!$X:$KO2S6_!t#&S6`!#]Sh6_O3Q4vQ6!$~s&S6a!#Fw/!#<aa!yj71Af5!#;F%0Q6=!$r+'Q56!%OV%6=Q5_!$;\'3!#<0-4!$q{:!#;nH>f0Q2jQ25Q!&$H'!#|r%1Q!%iU3!s>%!%m#$!}>+=f^f!#[/0!#}9~!#}91!s%%!$bt8FO2S6bQ5B!#g/'!sM16b!#gK8!~?EFf9!}J-4!~<0!sU0VQ1=f9O2!sV0!s2-!$sC:!s^$8!s^=!#G]'5zf9Q5H!#GF_!$#>B!}z%!$#$o!}dE!}+-!$\b&!#~zfi2I4__x8!s4$Ii2J4__x9!s4$JQ!yx>!#G<08O2S6c!wg$!$\a-6RO2Q6c!#G@,!&-1&7!$[R$!%ZZ$\!sh%Q1\f9f:O2!~6%6R!s;%YQ5a!$>Z$!#GW&6!~M/7O2O2!sP'1\f8!yu$6!#GTA!#G`O!s+$D!s+$I!s+$J!#Gr$!#3'11nO1O1!#g+1!%ug3n!#3856f7fZf^p!#gM+?!#3D,!#H:=Q1nQ!#Gc43!#Gc,40Q41Q2zQ1qQ2{O!&Fu+!s4$S6!%p{$!&>[B2|!%F#,8!%Fn$O3S6e!sd$tQ2{!&;|'S6f!&<#1!#a?9f1O4!&<<5S6gO2S6hO2S6iO2g01aWg01bo!sb$Q2{fyg01dIp!#_+&h!#Au'eg01eZ!t2&!tS$AQ1Y!t;$g01fiS6jQ18!#b0$k!#Fa%kQ6!$bz$of1!#XDG!#6h@!$Kv'4|Q3P!$RB,!sM2!$rR-!$Ri6O3S6l!#w@A6Z!#V=76[!#A4]!#5N@9Q!$jPL3mQ3d!#?,%69Q5LO3S6m!#A,L!%]2_Q6mQ!%%b7!#AAWk!#w`8!va;o!v7M3n!$V?$!v4'S6n!#vEp1AQ54Q2Tf2Q6=O2O2S6oQ53Q!#uI$!s6$p!s3$!$lL$6q!$\g%6Pf6!|0$f6Q6Q!s_%r!#6BXf0!#Vm/n!#_|%1oQ!}E%8O2!#W?'f7f9p+01cp+01d!#Az/!#O#B2i2K2Hx!u}$K!s+$0!#QCG!#cL9mf7fUp+01b!%,dO6s!tCB!#cOU1o!#cO&0fX!v7%!%$x`6tO8O5Q2zQ6dQ6ig01gS!#8c%3HQ4PQ!%MM&p+01f!tY0e!#[s$uO4Q3SQ4PO1S6vO3S6wp!#7E%p+01Yfug01i4Q!s=&p!#7M3jH!sB'O2Q6sQ6tg01k!#e}$Q6uQ6v!s1+!%a}I!$4l>!}E@j!#cM1!},?!v5$Yf0f0O2!{\%!%eF%O1!wX-!#T%B!%dGL!uK3!#oZ-!#eED3u!uKH!#3R$!#37&YQ3wQ3w!uV'!~4%f0!#@`&O2!u_MO7O9!#X\$lnS6x!ys6gQ37O4Q6vO3f!%wN$n<!}=%!#`s+!%U63p,2HL!#=DB!#Pd5!#<?C!#VH2!#<8$f!sU95!#<n$!%?_O!#K69!#<zV!#k^'68!#k^$y!#=2Zy!$5|,RO1!$<z$z!#:1'g01o\!sr7O5!#=\~!#=\$z!#=\sy!sr3!wZ:6nQ6\!$4Cb!s+$!#X/65ZQ6og020@S6{O2Q53Q6pQ6q!s?$rf9!#lX_>f0Q5Z!#F{%,1Sf7!#=`$7!&?i%g020]S6|O!#yP$!sQ'!%%D+!sV+2V!sH2g!sH4Z!sH2j!sH4_!sH12!t45c!sj2l!sH365!sj2!#MP'!sk,k!sI$6{O2!s$/Q!#o>%f7!#?J+6!#o<TQ!#4l3!#L^&4!#5+2,1SQ6|!s>4!&B[/!sC5g!sC?!$`T&2^!sC5!&A<-!s`5!&@v&64!s`6!&@6-!#7&$!s$1f1O2eQ6xg02!tn$!%eF<!sP$O:!#BZ-O8Q2zQ6eQ6hQ19Q1vQ6x!#PsJhO1O8Q6kO2O1g0239p!#jD&jp+01k!#PW+f1fsf1f0O2O6!#D$/6ee!tN$fQ6gg024d!sW$!w{&!&3|1fmO6!#Qi$g02!$;z%p!#Qg0f1fn!t6&5!u\04!#\W%40efk!s4'!s:&2~ep+01\!s3$!&94O2}!#B#%gO<ei2L3HFK!zG$Li2M3HIN!tL$Mi2N4HOUT!s4$N!tn%n20010!s#$12!s/&i2O1H!sK$Oi2P5Hstrm!s5$P!sZ+1!sZ3!sU'Q3HP!#4v$Q!sSER3HHD!s3$R!sSES3HPV!s3$S!sSET2HW!s2$T!sREU2HS!s2$U!sREV3Hsp!s3$V!sS?2!sS$W3Hol!sS$Wi2X3Hao!s3$X!w@=!t5'Y4Eout!s4$Y!sTEZ3Ein!s3$Z!u8E[2Lh!s2$[!sRE\2L!uc%\!sRE]2Lw!s2$]!v7E^2H!#b,$^i2_3HGR!s3$_i2`2MF!s2$`!t?Ea3HAG!s3$a!sSEb3HR!z$%b!sSEc3HR!tn%c!sSC!wcEd2Z!xe%d!sRC!s+$G!sxEe2Zs!s2$e!sREf2C!x\%f!umEg2C!x\%g!sREh2C!x\%h!x\Ei3HRL!s3$ii2j3Ha!%n3$ji2k3Ha!sy%ki2l3HS!&4U$li2m2H!y'%m!uZEn2H!#3x$!#6q%n21!sR<o2b!vZ%!wZ%Fi2p1X!s1$pi2q1!#5=$qi2r2m!tt%ro").
Qed.

(* DI and AF across the stores of a run into the walk's own frame *)
Local Ltac dia_top HDI HAF M :=
  lazymatch M with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes ?M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_top2D mb M1 X a bs H1 ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.DEFL_FR6a; lia)
                        ltac:(rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topD M1 a bs H1' ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.DEFL_FR6a; lia)
                        ltac:(rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(** * The scalar stores the front and the stages make: status (S + 8), wrap (S + 48), last_flush (S + 76), and the
    stream's msg (strm + 48) and adler (strm + 96) (U: Defl6u_1's BR_st / DI_st, Defl6u_E8's DI_st_msg) *)
Local Abbreviation BRm := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.Fd S p zp ds sp K) mem S p PBL).
Local Ltac other9D A := apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells_write_other; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; try (cbn; lia); exact A.
Local Ltac scalar_headD UPD :=
  intros m s v HB; pose proof HB as (A & B & C & D & E & G & H & I & J);
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE in *;
  split; [apply UPD; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE; try lia; exact A|];
  split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DS6a.ds6a_arrays in *; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.arrays_write_gap; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9D D|];
  split; [dsred; exact E|];
  split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_wbytes; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; try (cbn; lia);
          [exact G | intros x Hx; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.HFS_d S p zp ds sp K); cbn in Hx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE; lia]|];
  split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped_wbytes; exact H|]; split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped_wbytes; exact I|];
  intros x Hx; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.wbytes_grows; exact (J x Hx).

Lemma BR_st_statusD : forall m s v, BRm m s -> BRm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 v)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_status s v).
Proof using HH. scalar_headD (dsl_upd_status s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc). Qed.
Lemma BR_st_wrapD : forall m s v, BRm m s -> BRm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 48)) (Z_to_le_bytes 4 v)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_wrap s v).
Proof using HH. scalar_headD (dsl_upd_wrap s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc). Qed.
Lemma BR_st_last_flushD : forall m s v, BRm m s -> BRm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 76)) (Z_to_le_bytes 4 v)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_last_flush s v).
Proof using HH. scalar_headD (dsl_upd_last_flush s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc). Qed.

Local Ltac di_scalarD BRL :=
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BRL; exact HB
  | split; [ dsred; eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].

Lemma DI_st_statusD : forall m1 m X v a, DI m1 m X -> a = S + 8 -> DI m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) (Z_to_le_bytes 4 v)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_status X v).
Proof using HH. di_scalarD BR_st_statusD. Qed.
Lemma DI_st_wrapD : forall m1 m X v a, DI m1 m X -> a = S + 48 -> DI m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) (Z_to_le_bytes 4 v)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_wrap X v).
Proof using HH. di_scalarD BR_st_wrapD. Qed.
Lemma DI_st_last_flushD : forall m1 m X v a, DI m1 m X -> a = S + 76 ->
  DI m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) (Z_to_le_bytes 4 v)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_last_flush X v).
Proof using HH. di_scalarD BR_st_last_flushD. Qed.

Lemma zsl_upd_msgD : forall mem' strm' p' S' st v,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_scalars OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem' strm' p' S' st -> 0 <= strm' -> strm' + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_scalars OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes mem' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm' + 48)) (Z_to_le_bytes 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zp_msg p' v))) strm' p' S' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_msg st v).
Proof using .
  intros mem' strm' p' S' st v H HS0 HS1.
  exact (fields_write_field s6a_segs mem' strm' _ _ zsl_SIZE 6 48 8%nat (zp_msg p' v) H eq_refl
           ltac:(vm_compute; reflexivity) zsl_layout_within HS0 HS1).
Qed.

Lemma cset_msg_ioD : forall st v,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_msg st v) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input st /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_out_rev (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_msg st v) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_out_rev st /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_msg st v) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out st.
Proof using . intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_msgD : forall m1 m X v a, DI m1 m X -> a = strm + 48 ->
  DI m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) (Z_to_le_bytes 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zp_msg zp v))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strm X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_msg (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) v)).
Proof using HH.
  intros m1 m X v a HDI ->. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_msg_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_msgD m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

Lemma cset_adler_ioD : forall st v,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_adler st v) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input st /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_out_rev (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_adler st v) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_out_rev st /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_adler st v) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out st.
Proof using . intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_adlerD : forall m1 m X v a, DI m1 m X -> a = strm + 96 -> 0 <= v < 2 ^ 64 ->
  DI m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) (Z_to_le_bytes 8 v)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strm X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) v)).
Proof using HH.
  intros m1 m X v a HDI -> Hv. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_adler_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_adler s6a_segs m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

Local Ltac the_DI := match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.

Hypothesis HROMI : forall m, ROM m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m.
Hypothesis HK96 : FR + 96 + 4096 <= K.
Hypothesis CRCF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CkStmtF6a.crc32_run6aF.

Lemma ck_tabs_rngN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CkStmtF6a.ck_tabs_rngF RNG.
Proof using HF.
  pose proof (dkf_imgsh _ _ _ _ _ _ _ HF) as H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CkStmtF6a.ck_tabs_rngF, win_shad_rng.
  split; [|split; [|split]]; (eapply rng_sub; [exact H | ..]); vm_compute; intro Hc; discriminate Hc.
Qed.

(* the checksum call's premises from deflate()'s frame, over [PB + b, PB + b + n) (DGzA_7.ck_facts_pbD at offset b) *)
Lemma ck_facts_pbN : forall m1 m X b n,
  DI m1 m X -> AF m -> 0 <= b -> 0 < n -> b + n <= PBL ->
  1 <= PB + b
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.CRC_FR6A <= SP /\ SP <= 2 ^ 47 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m (SP - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.CRC_FR6A) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.CRC_FR6A
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (PB + b) n /\ (PB + b + n <= SP - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.CRC_FR6A \/ SP <= PB + b)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m SP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.CRC_FR6A
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (PB + b) n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (SP - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.CRC_FR6A) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.CRC_FR6A
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (PB + b) n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG (PB + b) n.
Proof using HF HK96 HL HROMI.
  intros m1 m X b n HDI HAF Hb Hn HnP.
  pose proof HDI as (_ & HR & _). pose proof HR as (_ & _ & _ & _ & _ & _ & HM & HC).
  pose proof HM as (_ & HRD & _ & MF & _).
  pose proof HAF as (RTC & _ & _ & _ & _ & H5 & _ & _ & H8 & TB & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _ & _ & _ & _ & HPB & _).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & _ & _ & _ & _ & A5 & _).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (FI & FK & _ & _ & _ & _ & FP & _ & _ & _ & _ & _ & _ & FPw & _).
  apartF 0%nat 5%nat A05.
  unfold amem_rng, SHB, HIGHMEM_LO, CRC_FR6A, DEFL_FR6a in *. unfold mapped in MF.
  split; [lia|]. split; [lia|]. split; [lia|].
  split; [intros x Hx; apply MF; lia|].
  split; [lia|]. split; [lia|]. split; [exact (HROMI m HRD)|]. split; [exact (proj1 RTC)|].
  split; [unfold stk_shz0 in *; eapply shz0_sub; [exact H8 | lia | lia | lia | lia]|].
  split; [apply shz0_shz; [lia | lia | eapply shz0_sub; [exact H5 | lia | lia | lia | lia]]|].
  split; [exact TB|]. split; [exact FI|].
  split; [eapply rng_sub; [exact FK | lia | lia]|].
  split; [eapply rng_sub; [exact FP | lia | lia]|].
  eapply wsr_subK; [exact FPw | lia | lia | lia].
Qed.

(** crc32(strm->adler, pending_buf + b, pending - b) from deflate()'s frame, ra' any return address: the model's
    crc_pending X b (D6U/Defl6x_2.adler_crc_pending), the call's frame below SP only *)
Lemma call_crcN : forall regs m1 m X b (ra' : word),
  DI m1 m X -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok ra' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ra' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (PB + b) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending X - b) ->
  0 <= b < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending X <= PBL -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 64 ->
  (forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending X -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf X) i < 256) ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_crc32) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra' M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M X /\ AF M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.CRC_FR6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.CRC_FR6A)] m M
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateGz.crc_pending X b))) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_clob6a = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)
    /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateGz.crc_pending X b)) < 2 ^ 32.
Proof using CRCF HF HK96 HL HROMI HWF.
  intros regs m1 m X b ra' HDI HAF Hret P1 P2 P10 P11 P12 Hbp Hp Had Hby.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.adler_crc_pending.
  set (k := Z.to_nat (ds_pending X - b)).
  assert (Esl : arr_slice (ds_pending_buf X) b (ds_pending X - b)
                = map (fun c : byte => bv_unsigned c) (fbytes (arr_get (ds_pending_buf X)) b k)).
  { unfold arr_slice. symmetry. subst k. apply bZ_fbytes_slice. intros i Hi. apply Hby. lia. }
  pose proof HDI as (HB & HR & HS3).
  pose proof (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & Hpb).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (wf_lbs _ HWF) as Wlbs.
  set (bs := fbytes (arr_get (ds_pending_buf X)) b k).
  assert (Lbs : Z.of_nat (length bs) = ds_pending X - b) by (unfold bs; rewrite fbytes_length; subst k; lia).
  assert (Hrd : rdn s6a_segs m (zw (PB + b)) (length bs) = Some bs).
  { unfold bs. rewrite fbytes_length.
    apply (cells_rdn s6a_segs m PB PBL); [exact Hpb | lia | subst k; lia | lia | lia]. }
  destruct (ck_facts_pbN m1 m X b (ds_pending X - b) HDI HAF ltac:(lia) ltac:(lia) ltac:(lia))
    as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15).
  destruct (CRCF RNG m regs (cs_adler (ds_strm X)) (PB + b) bs SP ra' Hrd Had B1 ltac:(rewrite Lbs; lia)
              B2 B3 B4 ltac:(rewrite Lbs; exact B5) ltac:(rewrite Lbs; exact B6) B7 B8 B11 B9
              (fun _ => ltac:(rewrite Lbs; exact B10)) Hret P1 P2 P10 P11 ltac:(rewrite Lbs; exact P12) B12 B13
              ltac:(rewrite Lbs; exact B14) (fun _ => ltac:(rewrite Lbs; exact B15)) ck_tabs_rngN)
    as (R & m' & Hms & R10 & R2 & Hfr & Hag & HGR' & HMI' & HSK').
  replace (zw A6A_CRC32) with ((waddr! AddrAU.f_crc32) : word) in Hms by (apply bv_eq; reflexivity).
  assert (Hag' : agree_out [(SP - CRC_FR6A, CRC_FR6A)] m m').
  { apply (stk_out_tighten _ _ SP CRC_FR6A Hag B9 HSK'); unfold CRC_FR6A, HIGHMEM_LO, DEFL_FR6a in *; lia. }
  pose proof HR as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & MF & _) & _). unfold mapped in MF.
  exists R, m'. split; [exact Hms|].
  split.
  { apply (DI_agree6a ROM mem S p zp ds flush ra sp K DEFL_FR6a HA m1 m m' X _ HDI Hag').
    - intros x [Hx|[]]. cbn in Hx. unfold CRC_FR6A, DEFL_FR6a, HIGHMEM_LO in *. lia.
    - intros x [Hx|[]]. cbn in Hx. apply MF. unfold CRC_FR6A, DEFL_FR6a, HIGHMEM_LO in *. lia.
    - exact HGR'. }
  split.
  { apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA _ m m' HAF Hag').
    - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO, CRC_FR6A, DEFL_FR6a in *. lia.
    - intros x [Hx|[]]. cbn in Hx. unfold IMG6A_LO, IMG6A_HI, CRC_FR6A, DEFL_FR6a, HIGHMEM_LO in *. lia. }
  split; [exact Hag'|].
  split; [change (reg_get R 10 = zw (crc32_upd (cs_adler (ds_strm X)) (arr_slice (ds_pending_buf X) b (ds_pending X - b))));
          rewrite R10, Esl; reflexivity|].
  split; [exact R2|]. split; [exact Hfr|].
  rewrite Esl. apply crc32_upd_range. intros c Hc. apply in_map_iff in Hc as (x & <- & _).
  pose proof (bv_unsigned_in_range _ x) as Rx. unfold bv_modulus in Rx. cbn in Rx. lia.
Qed.

Hypothesis CRCZF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CkZF6a.crc32_z_run6aF.

(** zlib 1.4 (mmap-port           ): the same call to crc32_z (       ), which HCRC_UPDATE calls at 1.4; on
    D6A/CkZF6a.crc32_z_run6aF (no 32-bit length premise). crc32_z(strm->adler, pending_buf + b, pending - b)
    from deflate()'s frame, ra' any return address: the model's
    crc_pending X b (D6U/Defl6x_2.adler_crc_pending), the call's frame below SP only *)
Lemma call_crczN : forall regs m1 m X b (ra' : word),
  DI m1 m X -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok ra' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ra' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (PB + b) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending X - b) ->
  0 <= b < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending X <= PBL -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 64 ->
  (forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending X -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf X) i < 256) ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_crc32_z) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra' M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M X /\ AF M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.CRC_FR6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.CRC_FR6A)] m M
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateGz.crc_pending X b))) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_clob6a = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)
    /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateGz.crc_pending X b)) < 2 ^ 32.
Proof using CRCZF HF HK96 HL HROMI HWF.
  intros regs m1 m X b ra' HDI HAF Hret P1 P2 P10 P11 P12 Hbp Hp Had Hby.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.adler_crc_pending.
  set (k := Z.to_nat (ds_pending X - b)).
  assert (Esl : arr_slice (ds_pending_buf X) b (ds_pending X - b)
                = map (fun c : byte => bv_unsigned c) (fbytes (arr_get (ds_pending_buf X)) b k)).
  { unfold arr_slice. symmetry. subst k. apply bZ_fbytes_slice. intros i Hi. apply Hby. lia. }
  pose proof HDI as (HB & HR & HS3).
  pose proof (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & Hpb).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (wf_lbs _ HWF) as Wlbs.
  set (bs := fbytes (arr_get (ds_pending_buf X)) b k).
  assert (Lbs : Z.of_nat (length bs) = ds_pending X - b) by (unfold bs; rewrite fbytes_length; subst k; lia).
  assert (Hrd : rdn s6a_segs m (zw (PB + b)) (length bs) = Some bs).
  { unfold bs. rewrite fbytes_length.
    apply (cells_rdn s6a_segs m PB PBL); [exact Hpb | lia | subst k; lia | lia | lia]. }
  destruct (ck_facts_pbN m1 m X b (ds_pending X - b) HDI HAF ltac:(lia) ltac:(lia) ltac:(lia))
    as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15).
  destruct (CRCZF RNG m regs (cs_adler (ds_strm X)) (PB + b) bs SP ra' Hrd Had B1
              B2 B3 B4 ltac:(rewrite Lbs; exact B5) ltac:(rewrite Lbs; exact B6) B7 B8 B11 B9
              (fun _ => ltac:(rewrite Lbs; exact B10)) Hret P1 P2 P10 P11 ltac:(rewrite Lbs; exact P12) B12 B13
              ltac:(rewrite Lbs; exact B14) (fun _ => ltac:(rewrite Lbs; exact B15)) ck_tabs_rngN)
    as (R & m' & Hms & R10 & R2 & Hfr & Hag & HGR' & HMI' & HSK').
  replace (zw A6A_CRC32Z) with ((waddr! AddrAU.f_crc32_z) : word) in Hms by (apply bv_eq; reflexivity).
  assert (Hag' : agree_out [(SP - CRC_FR6A, CRC_FR6A)] m m').
  { apply (stk_out_tighten _ _ SP CRC_FR6A Hag B9 HSK'); unfold CRC_FR6A, HIGHMEM_LO, DEFL_FR6a in *; lia. }
  pose proof HR as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & MF & _) & _). unfold mapped in MF.
  exists R, m'. split; [exact Hms|].
  split.
  { apply (DI_agree6a ROM mem S p zp ds flush ra sp K DEFL_FR6a HA m1 m m' X _ HDI Hag').
    - intros x [Hx|[]]. cbn in Hx. unfold CRC_FR6A, DEFL_FR6a, HIGHMEM_LO in *. lia.
    - intros x [Hx|[]]. cbn in Hx. apply MF. unfold CRC_FR6A, DEFL_FR6a, HIGHMEM_LO in *. lia.
    - exact HGR'. }
  split.
  { apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA _ m m' HAF Hag').
    - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO, CRC_FR6A, DEFL_FR6a in *. lia.
    - intros x [Hx|[]]. cbn in Hx. unfold IMG6A_LO, IMG6A_HI, CRC_FR6A, DEFL_FR6a, HIGHMEM_LO in *. lia. }
  split; [exact Hag'|].
  split; [change (reg_get R 10 = zw (crc32_upd (cs_adler (ds_strm X)) (arr_slice (ds_pending_buf X) b (ds_pending X - b))));
          rewrite R10, Esl; reflexivity|].
  split; [exact R2|]. split; [exact Hfr|].
  rewrite Esl. apply crc32_upd_range. intros c Hc. apply in_map_iff in Hc as (x & <- & _).
  pose proof (bv_unsigned_in_range _ x) as Rx. unfold bv_modulus in Rx. cbn in Rx. lia.
Qed.


End Walk.
End FXG.
