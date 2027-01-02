(*         (Part D, the plain twins,           ): deflate_stored on the dsl PLAIN image (D6P), the kit and the loop head
   blocks. P's deflate_stored (AddrP.f_deflate_stored, 0x7c0 bytes) is efl's, modulo relocation; it is NOT the UBSan
   one, so this walk is the D6U walk (the DeflStored6u files) redone on the P code: flush_pending and read_buf are inlined, the
   frame is 160 bytes, and the loop's constants live in frame slots, not in callee-saved registers.
   Frame: K = 192 = 160 + 32 (the deepest callee frame: _tr_stored_block and adler32 take 32), FR = 160.
           (E14c-P): K is now 240 = 160 + 80, crc32_z's frame at wrap 2.
   Registers kept (HREGS): s0 = S, sp = SP = sp - 160, s8 = 0xffff (MAX_STORED), s9 = S + 5928 (matches; insert at +4,
   bi_valid at +12, high_water at +16). Frame slots (FRM), written by the prologue: SP+0 = flush - 4, SP+8 = avail_in at
   entry (lw: sign-extended), SP+16 = 1 until the last block (then 0), SP+24 = (flush <> 4), SP+32 = flush,
   SP+40 = flush ^ 4, SP+48 = min_block. NEW.
              (          , zlib 1.4; listing                                               , deflate_stored at deflate+0xdbc,
                           ): the 1.4 code keeps s0 = S, s7 = s10 = S + 5928 (s7 is reused for strm in the inlined
   flush_pending, +0x218 .. +0x298, and set back from s10), s8 = 0xffff (MAX_STORED), s9 = 0xfffe; the frame slots are
   SP+8 = used (avail_in at entry, lw: sign-extended), SP+16 = 1 until the last block (then 0), SP+24 = flush,
   SP+32 = (flush <> Z_NO_FLUSH), SP+40 = min_block (sext.w), SP+48 = (flush == Z_FINISH); SP+0 is not written.
   The loop's len / all / break blocks follow zlib 1.4 (`all = len >= left && len - left == avail_in`). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import DeflSlow6_1p DeflSlow6_2p DeflSlow6_3p DeflSlow6_4p DeflSlow6_5p DeflSlow6_5bp DeflSlow6_6p DeflSlow6_7p DeflSlow6_Mp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel RefDeflStored2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Segs6p Callee6p TreesRod6p TreesApi6p TrStored6p TrFlushBits6p
  DeflBlkApi6p DeflKit6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DeflStored6p_1 () := KReplay.lz_vm "#%08C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t-U4D17b3D6P9DeflKit6p2DIC;!so]>DeflStored6p_13FXG?DSTORED_FRAME6p!t,r<!t,,6pC<!t&p4Walk5HREGS!xN25Logic2eq00C8!xFUPropExec4getrK!ytD!{1>1Z!{&/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zw!sjY8DSLayout6p_strm!tXd6szwrapC!|yr<cs_avail_out!t's7ds!us%!zzv7lh_have!z|83and00C56Stdlib6ZArith6BinInt1Z2le!z5@1!v#s>ds_block_star!w-t;!w-%!t&%!uk=!sB=3pow!tct!yp+in!{dY7BitsLib2BR!#8PZ2DP5DPImg5psegs!#9?iFd!vh=mul!yTwlit_bufsize!u;jRZ!tvs9ds_wind!ybu7ds_prev!s~wheadI!~l?0!vFx_!x9Z!#7t@ds_hash!t'$!#=n9x00I!#=nT6CatSim6msteps!#>Yamkst!{+_6Segs6p7s6p_ro!#9Uw6b2a_pc!#BTwb2_l0!t${hv!t$w4b2_l!#J#;4bool00!#84X9!#@r$Tac6reg_inK!t5<list!#DB3!sF31K!tuA2!#:'`6BR_out!#DDa;dsl_scalars!sqb:dsl_arrays!#3Ue9TreeM!s0$tree_len!toc9dsl_pendA!soY6MemRel9!s7$!wB]!sm&6mapped!uJb8dsl_SIZE!snb=p!v8$ing_bufC!#FJ7notK!#T1B2!v2`5cell!xUc8p!#>;%!t{<3na!}u?!sE$!#HIf6ZIface7arr_len!sxrget!#Oydprev!slehea!{/[Z!#47&z!#47c!sq'9zsl_inpu!#=r_<DeflBlkApi6p8zsl_outA!#Frh6RZmisc!ssi3CST!u_l5rod6p!tgjGDo!#Kf<sub!#3m75proj1!tP_:TreesRod6pAtrees_rod_clear!uQa!vH0;got6p!s}%!u?=2!~Sm3arr!#Hvr8cs!|8&!wn<ad!#Ps<6of_natC!#8d;length!u+s:cs_out_rev!w@86eq_ind!{+i<region_fact!#4Hb6zp!#C:]!sl'5zp!#Wq[8!|&'@!#?e$!|%$ap!#[RX!}$73R!|ra!sq-9trod_ok6p!#PP7!#eT$0I4!z[&9micromega:ZM!s1';!zp%!tS$!#mX=!#I$$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#NZ=!v>$!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#m^72eq!#P<C1!t:A=!t:0C!zh<4find!v^E!w%F7!#Zu8or!#T-Z!#4I'5tr_lo!skfhi!skb8tr_sde!#C0`<DeflSlow6_1p6wf_lbs!#3o?3!sD@!|VF5!t}j2p4hide!stl6hidd!#LvW!#=-59dsh_flush!svi8!#;W%i!|K6;ZifyClasses;rew_iff!#?d6Peano2lt!siB5mkre!#]\<3nat!#s;44Znat5Nat2Z6inj_lt!#6+H5!#B|;3fs!#CA,5Lists7ListDef3nth!#9Z<prod!$%D`!#Gq/3ZRFK!t;A1!u<=snd!#|p@;bv_unsigned!#M?lzrh_O!sul6zrh_HD!svqPV!ueqW!#|-wNZF_rng!#KH<eqb!#jxwF4!tF$!$/RY2DP2Zd4DS6p@ds6p!#|F/!#^C^4cell!tdf=!td$!#|}'!#7kh6p9cell_low4!#L5a<zsl!#}/+!xl<ltb!~Z<4andb!sa<8ltb_spec!#4w;8BoolSpec00K!#5_96Forall02I!xBY!#mk$8sidecond!#ASZ!sn+c_deno!yxZ!#oI+3mkE!#6Q<app!t/c6NoVals!#Aok3dfF!#VFr?ds_dyn_ltree_fc!t-{d!t-'!w{cF0'K!zEi5!snY!$7n,4e!#N#$!t^i1K!$EO?5Instr;branch_!u8p1!snj;!snj<!snj4!snj3!w`T6!#;E_<cell_read_!#b83!#Pr$8!#`m$_r!#G#H1!#cE<modul!#hr<9mod_smallK!#T'?!#\S/2!tdD5Psatz06!sOK2!tLN1!$/6^3rd!#b5Y!$E@-ed!#xtC1!$Pu:?!s<26BvBase=bytes_le_to_Z!#M0=9is_nonne!#D}<>pow_po!sND:pow!sJ&!woK4!#TI=3Pol!$JCA!#YkE4!wed<!$HM$!{=<!t?26!#Bw<o!#>cZ:FillWinMem!t\&32_u64!#J|wszw_sub!#CeB1!#Bu_9scs!#Bvh=!t^%_of_rev!#ad73and!t~[!t7,7pins_okI!#8th0!#3>dvv!uJc8vb_go!#ELX!#CO2;LmatchModel8wb_range!s~sp!s~'!v[c3vf!y$d8f!v\'!yqcrg!so$!#MH_6!#vu$00K!slg!~=a7flat_ok!sk`6sok!sj\!wl-!v{&!wld;symex!#nT$!$`~q4dsCp!w~`9sym!$dc%1!y]asentry00I!t]j!#Tn`3run!x#d!uH$!t]%!$OV=N00!#dE@5bv_eq!|#aregs!|#e_reg!#3|dchang!$AGZ!sn-sr_pi!$D[Z!uJ&5sr_id!v5ainv!vyc4s_pc!sh`9mem!#@h^!v-+_log!#{C9x01!#D%v9HREGS_via!#PT;tra!xWb6s!$B#$3!|x%7tactics<f_equal_hel!#_1c:!$P]$_su!#i~w3FRM!s~w8FRM_kee!$lYf!$:a%6!#JK$!swf:!#`6%Blk3MIN!#a0rCds!$L~-!$^b$!$Z|xd!$Z|y7b2d_brk!#[ES!#_7j6!snj7!snj=!#n#<eq!#n#A7reflect00!#k;<or!#oO=neg!#oO<4lan!$l8=lor!$0z75False!ta4!sC%9!sC$_ind!$$[59SatDivModCZ_mod!#Xv%!#X}<!$5r27!vH<:comparison!#qK-!sL>2!u6,7!$&?%?Relation!$':+flexivity!sTEBPreOrder_R!s]&e!v{<;le_preorder!%/bH6bv_eqb".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(*         (E14c-P): 160 + 80, crc32_z's frame below deflate_stored's at wrap 2 (was 192: adler32's 32) *)
Definition DSTORED_FRAME6p : Z := 240.
Definition DSTORED_FR6p : Z := 160.

(* a 2-aligned base plus a doubled index stays 2-aligned (D6U/Lmatch6u_run's helper; D6S has none) *)
Lemma even_plus_shl1 : forall p i, p mod 2 = 0 -> 0 <= p -> 0 <= i -> (p + i * 2 ^ 1) mod 2 ^ 1 = 0.
Proof using .
  intros p i Hp H0 Hi. change (2 ^ 1) with 2.
  rewrite Z.add_mod, Hp, Z.mod_mul by lia. reflexivity.
Qed.

(* stops: every block boundary of deflate_stored and the five callees (                       the 1.4 code's) *)
Definition dsCp : cfg :=
  CFG dfFB [] [EVar 1%nat]
      [(addr! (AddrP.f_deflate_stored + 0xa4)); (addr! (AddrP.f_deflate_stored + 0xb4)); (addr! (AddrP.f_deflate_stored + 0xb8));
       (addr! (AddrP.f_deflate_stored + 0xd8)); (addr! (AddrP.f_deflate_stored + 0x100)); (addr! (AddrP.f_deflate_stored + 0x104));
       (addr! (AddrP.f_deflate_stored + 0x11c)); (addr! (AddrP.f_deflate_stored + 0x154)); (addr! (AddrP.f_deflate_stored + 0x15c));
       (addr! (AddrP.f_deflate_stored + 0x184)); (addr! (AddrP.f_deflate_stored + 0x188)); (addr! (AddrP.f_deflate_stored + 0x194));
       (addr! (AddrP.f_deflate_stored + 0x1b0)); (addr! (AddrP.f_deflate_stored + 0x1cc)); (addr! (AddrP.f_deflate_stored + 0x228));
       (addr! (AddrP.f_deflate_stored + 0x24c)); (addr! (AddrP.f_deflate_stored + 0x294)); (addr! (AddrP.f_deflate_stored + 0x2a4));
       (addr! (AddrP.f_deflate_stored + 0x2d0)); (addr! (AddrP.f_deflate_stored + 0x30c)); (addr! (AddrP.f_deflate_stored + 0x348));
       (addr! (AddrP.f_deflate_stored + 0x370)); (addr! (AddrP.f_deflate_stored + 0x374)); (addr! (AddrP.f_deflate_stored + 0x37c));
       (addr! (AddrP.f_deflate_stored + 0x388)); (addr! (AddrP.f_deflate_stored + 0x3a0)); (addr! (AddrP.f_deflate_stored + 0x3b0));
       (addr! (AddrP.f_deflate_stored + 0x3f4)); (addr! (AddrP.f_deflate_stored + 0x418)); (addr! (AddrP.f_deflate_stored + 0x43c));
       (addr! (AddrP.f_deflate_stored + 0x480)); (addr! (AddrP.f_deflate_stored + 0x498)); (addr! (AddrP.f_deflate_stored + 0x4bc));
       (addr! (AddrP.f_deflate_stored + 0x4c0)); (addr! (AddrP.f_deflate_stored + 0x4f0)); (addr! (AddrP.f_deflate_stored + 0x4f8));
       (addr! (AddrP.f_deflate_stored + 0x53c)); (addr! (AddrP.f_deflate_stored + 0x568)); (addr! (AddrP.f_deflate_stored + 0x5ac));
       (addr! (AddrP.f_deflate_stored + 0x5d4)); (addr! (AddrP.f_deflate_stored + 0x5d8)); (addr! (AddrP.f_deflate_stored + 0x5e8));
       (addr! (AddrP.f_deflate_stored + 0x5ec));
       (addr! (AddrP.f_deflate_stored + 0x62c)); (addr! (AddrP.f_deflate_stored + 0x644)); (addr! (AddrP.f_deflate_stored + 0x6c4));
       (addr! (AddrP.f_deflate_stored + 0x704)); (addr! (AddrP.f_deflate_stored + 0x720)); (addr! (AddrP.f_deflate_stored + 0x744));
       (addr! (AddrP.f_deflate_stored + 0x78c)); (addr! (AddrP.f_deflate_stored + 0x7a4));
       AddrP.f__tr_stored_block; AddrP.f__tr_flush_bits; AddrP.f_memcpy; AddrP.f_adler32; AddrP.f_crc32] [].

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
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 160).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation BRm := (BR DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc (DeflKit6p.Fd S p zp ds sp DSTORED_FRAME6p) mem S p PBL).
Local Abbreviation RZ := (DeflKit6p.RZ ROM mem S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation GD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.GD S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation GDo := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.GDo S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).

Let HL : ZRH6p DSTORED_FRAME6p mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6p ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

(* ------------------------------------------------------------------ *)
(* Register and frame invariants (set by the prologue) *)
(* ------------------------------------------------------------------ *)

Local Abbreviation USEDX := (szwrap 32 (cs_avail_in (ds_strm ds))).
Local Abbreviation MINB := (wrap32 (MIN (ds_pending_buf_size ds - 5) (ds_w_size ds))).
Local Abbreviation NZF := (if flush =? 0 then 0 else 1).  (* 1.4: SP+32 = (flush <> Z_NO_FLUSH) *)
Local Abbreviation F4 := (if flush =? 4 then 1 else 0).  (* 1.4: SP+48 = (flush == Z_FINISH) *)

(* 1.4: s0 = S, sp = SP, s7 = S + 5928 (set back from s10 after the inlined flush_pending), s8 = 0xffff, s9 = 0xfffe,
   s10 = S + 5928 *)
Definition HREGS (R : bvmap 5 word) : Prop :=
  getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 23 = zw (S + 5928) /\ getr R 24 = zw 65535 /\ getr R 25 = zw 65534
  /\ getr R 26 = zw (S + 5928).

Lemma HREGS_via : forall R R' L,
  HREGS R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  forallb (fun r : reg => negb (reg_in r L)) [8; 2; 23; 24; 25; 26]%bv = true ->
  HREGS R'.
Proof using .
  intros R R' L (A8 & A2 & A23 & A24 & A25 & A26) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X8 & X2 & X23 & X24 & X25 & X26 & _).
  unfold HREGS. rewrite !Hfr by assumption.
  repeat split; assumption.
Qed.

Local Abbreviation HREGS_via3 := HREGS_via.

(* the frame slots; [ln] = SP+16, 1 until the last block is emitted *)
Definition FRM (ln : Z) (m : word -> option byte) : Prop :=
  cell DPImg.psegs m (SP + 8) 8 (USEDX mod 2 ^ 64) /\ cell DPImg.psegs m (SP + 16) 8 ln
  /\ cell DPImg.psegs m (SP + 24) 8 flush /\ cell DPImg.psegs m (SP + 32) 8 NZF
  /\ cell DPImg.psegs m (SP + 40) 8 MINB /\ cell DPImg.psegs m (SP + 48) 8 F4.

Lemma FRM_keep : forall ln m1 m X, DI m1 m X -> FRM ln m1 -> FRM ln m.
Proof using HH.
  intros ln m1 m X HDI (A8 & A16 & A24 & A32 & A40 & A48).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold DSTORED_FRAME6p in Hsp.
  unfold FRM.
  repeat split; (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.top_keep _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | eassumption | unfold DSTORED_FR6p; lia | cbn; lia]).
Qed.

(* the pinned values' ranges: min_block <= w_size (the lz contract's SAFE carries it), flush in 0..5 *)
Hypothesis HMB : 0 <= MINB < 32769.
Lemma NZF_rng : 0 <= NZF < 2.
Proof using HMB. destruct (flush =? 0); lia. Qed.
Lemma F4_rng : 0 <= F4 < 2.
Proof using HMB. destruct (flush =? 4); lia. Qed.

(* pv: 32 = S, 33 = SP; block values from 34 *)
Definition HPINS : list (Z * expr) :=
  [(8, EVar 32%nat); (2, EVar 33%nat); (23, EAdd (EVar 32%nat) (ELit 5928)); (24, ELit 65535); (25, ELit 65534);
   (26, EAdd (EVar 32%nat) (ELit 5928))].

Definition dsVB : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63)].

Local Ltac unhide H := unfold hidden in H.
Local Ltac norm_sx H := rewrite ?le_bytes_sx32 in H.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via3 _ _ _ HRG Hfr); reflexivity.

Local Ltac nf := cbn [dfF].

Local Ltac rod_read :=
  lazymatch goal with
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get length_code_a ?i =>
      eapply (length_code_read R6p DPImg.psegs m trod_ok6p ltac:(eassumption) i a); first [reflexivity | cbn [tr_length_code R6p]; lia]
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get dist_code_a ?i =>
      eapply (dist_code_read R6p DPImg.psegs m trod_ok6p ltac:(eassumption) i a); first [reflexivity | cbn [tr_dist_code R6p]; lia]
  end.

Local Ltac head_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = pb ?t ?i =>
      match goal with H : cells sg m ?P 2 2%nat ?len (arr_get t) |- _ =>
        eapply (pb_read2 sg m P len t i a H); [lia | arr_range_auto | lia] end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                          rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | apply even_plus_shl1; [assumption | lia | nf; lia]
            | nf; change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | nf; head_read
            | nf; symex_read_auto
            | nf; rod_read
            | nf; symex_sok_auto
            | nf; symex_store_auto
            | intros; nf; first [apply pb_range | apply wb_range | apply Z.mod_pos_bound; lia | lia] ].

Local Ltac run_gen base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dsVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs dsCp fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINS fuel dirs rds pinsx vbx pvx X.

Local Ltac open_di HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6p_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped in MF;
  let HRT := fresh "HRT" in let HGOT := fresh "HGOT" in pose proof (proj1 HRC) as HRT; pose proof (proj2 HRC) as HGOT; unfold got6p_clear in HGOT;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let RODS := fresh "RODS" in pose proof (mapped_rod_apart R6p DPImg.psegs _ S 5968 trod_ok6p HRT MS ltac:(lia) ltac:(lia)) as RODS;
  let RODP := fresh "RODP" in pose proof (mapped_rod_apart R6p DPImg.psegs _ (p_pending_buf p) PBL trod_ok6p HRT MP ltac:(lia) ltac:(pose proof (wf_lbs _ HWF); lia)) as RODP;
  cbn [tr_lo tr_hi tr_sdesc R6p] in RODS, RODP; apply hide in RODS; apply hide in RODP;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MWm := fresh "MWm" in let MPm := fresh "MPm" in let MHm := fresh "MHm" in let MZm := fresh "MZm" in
  let T := fresh "T" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MWm; cbv beta in MWm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 3 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MPm; cbv beta in MPm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 4 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  let UO := fresh "UO" in pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO;
  let UHD := fresh "UHD" in let UPV := fresh "UPV" in let UW := fresh "UW" in
  pose proof (zrh_HD _ _ _ _ _ _ _ HL) as UHD; pose proof (zrh_PV _ _ _ _ _ _ _ HL) as UPV; pose proof (zrh_W _ _ _ _ _ _ _ HL) as UW;
  unfold DSTORED_FRAME6p in Hsp, MF.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, zsl_SIZE, DSTORED_FRAME6p, DSTORED_FR6p in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P23 := fresh "P23" in let P24 := fresh "P24" in
  let P25 := fresh "P25" in let P26 := fresh "P26" in
  pose proof HRG as (P8 & P2 & P23 & P24 & P25 & P26);
  pose proof NZF_rng; pose proof F4_rng.

(* the frame cells in m, from FRM on the DI base *)
Local Ltac open_frm HDI HF :=
  let F := fresh "F" in pose proof (FRM_keep _ _ _ _ HDI HF) as F;
  let F8 := fresh "F8" in let F16 := fresh "F16" in let F24 := fresh "F24" in
  let F32 := fresh "F32" in let F40 := fresh "F40" in let F48 := fresh "F48" in
  destruct F as (F8 & F16 & F24 & F32 & F40 & F48).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].

Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].

Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].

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
              | KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_ins_h ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pending ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_match ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_available ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_out ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
              | KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_prev ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_head ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFrame => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.

Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.

Lemma szw_add_l : forall a b, szwrap 32 (szwrap 32 a + b) = szwrap 32 (a + b).
Proof using HMB. intros a b. apply szwrap_of_mod; [lia|]. rewrite Zplus_mod, (szwrap_eqm 32 a) by lia. rewrite <- Zplus_mod. reflexivity. Qed.
Lemma szw_add_r : forall a b, szwrap 32 (a + szwrap 32 b) = szwrap 32 (a + b).
Proof using HMB. intros a b. rewrite (Z.add_comm a), szw_add_l, Z.add_comm. reflexivity. Qed.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite ?szw_add_l, ?szw_add_r; f_equal; f_equal; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.

(* the state cells deflate_stored reads beyond DS6p's accessors *)
Lemma ds6p_pbs : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 24) 8 (ds_pending_buf_size ds).
Proof using . intros mem0 S0 p0 ds0 H. exact (fields_nth DPImg.psegs mem0 S0 _ _ 3 24 8%nat _ H eq_refl eq_refl). Qed.
Lemma ds6p_matches : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 5928) 4 (ds_matches ds).
Proof using . intros mem0 S0 p0 ds0 H. exact (fields_nth DPImg.psegs mem0 S0 _ _ 54 5928 4%nat _ H eq_refl eq_refl). Qed.
Lemma ds6p_bi_valid : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 5940) 4 (ds_bi_valid ds).
Proof using . exact (dsl_bi_valid DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma ds6p_high_water : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 5952) 8 (ds_high_water ds).
Proof using . exact (dsl_high_water DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma ds6p_window_size : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 104) 8 (ds_window_size ds).
Proof. exact (dsl_window_size DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

(* ------------------------------------------------------------------ *)
(* +0x104: the loop head: a0 = strm, have = (bi_valid + 42) >> 3; avail_out (lw) <u have ? +0x35c (out) : +0x11c *)
(* ------------------------------------------------------------------ *)

Definition lh_have (X : deflate_state) : Z := (ds_bi_valid X + 42) / 8.
Definition lh_pc (X : deflate_state) : word :=
  if cs_avail_out (ds_strm X) <? lh_have X then ((waddr! (AddrP.f_deflate_stored + 0x37c)) : word)
  else ((waddr! (AddrP.f_deflate_stored + 0x11c)) : word).

Lemma szw_sub : forall a b, szwrap 32 (szwrap 32 a - b) = szwrap 32 (a - b).
Proof using HMB. intros a b. apply szwrap_of_mod; [lia|]. rewrite Zminus_mod, (szwrap_eqm 32 a) by lia. rewrite <- Zminus_mod. reflexivity. Qed.

(* avail_out is loaded with lw (sign-extended) and compared unsigned: for avail_out >= 2^31 the 64-bit value is huge *)
Local Ltac u64_side :=
  try change (2 ^ 3) with 8; rewrite ?szw_sub; repeat (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.szwrap32_u64 by lia);
  repeat match goal with |- context [?a <? 2 ^ 31] => destruct (Z.ltb_spec a (2 ^ 31)) end; lia.

Lemma have_rng : forall b, 0 <= b <= 64 -> 5 <= (b + 42) / 8 <= 14.
Proof using HMB. intros b Hb. split; [apply Z.div_le_lower_bound | apply Z.div_le_upper_bound]; lia. Qed.

(* 1.4: ld a0,0(s0) (strm); lw a2,12(s7) (bi_valid); lw a1,32(a0) (avail_out); a2 = have; bltu a1,a2 -> +0x37c *)
Lemma lh_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_bi_valid X <= 64 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x104)) : word) m s6p_rom) (mkst R (lh_pc X) m s6p_rom)
    /\ HREGS R /\ getr R 10 = zw strm
    /\ getr R 11 = zw (szwrap 32 (cs_avail_out (ds_strm X))) /\ getr R 12 = zw (lh_have X)
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X HDI HRG Hbv Hao. open_di HDI. open_hregs HRG.
  pose proof (ds6p_bi_valid _ _ _ _ Hsc) as C5940. pose proof (ds6p_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (zsl_avail_out DPImg.psegs _ _ _ _ _ Zs) as C32.
  unfold lh_pc, lh_have. pose proof (have_rng _ Hbv) as Hh8.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) ((ds_bi_valid X + 42) / 8)) as [Hlt|Hge].
  - run 8%nat [true] [RVal (EVar 34); RVal (EVar 35); RVal (EVar 36)] NoPins
      [(34%nat, 2 ^ 63); (35%nat, 65); (36%nat, 2 ^ 32)] [strm; ds_bi_valid X; cs_avail_out (ds_strm X)] X;
      try u64_side.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  - run 8%nat [false] [RVal (EVar 34); RVal (EVar 35); RVal (EVar 36)] NoPins
      [(34%nat, 2 ^ 63); (35%nat, 65); (36%nat, 2 ^ 32)] [strm; ds_bi_valid X; cs_avail_out (ds_strm X)] X;
      try u64_side.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.


(* ------------------------------------------------------------------ *)
(* +0x11c (1.4): s11 = block_start (lw), s6 = strstart (lw), s5 = left = strstart - block_start (subw), s1 = 0xffff;
   left > 0xfffe ? (+0x14c) : avail_in (lw) <u 0xffff - left ? (+0x178: s1 = left + avail_in) : (+0x13c);
   a1 = have' = avail_out - have (subw); len (s1) <u have' ? +0x184 (len kept) : +0x154 (len := have') *)
(* ------------------------------------------------------------------ *)

Definition b2_l (X : deflate_state) : Z := ds_strstart X - ds_block_start X.
Definition b2_hv (X : deflate_state) : Z := cs_avail_out (ds_strm X) - lh_have X.
(* zlib 1.4: len = MAX_STORED; if (left < len && avail_in < len - left) len = left + avail_in *)
Definition b2_l0 (X : deflate_state) : Z :=
  if (b2_l X <? 65535) && (cs_avail_in (ds_strm X) <? 65535 - b2_l X) then b2_l X + cs_avail_in (ds_strm X) else 65535.
Definition b2a_pc (X : deflate_state) : word :=
  if b2_l0 X <? b2_hv X then ((waddr! (AddrP.f_deflate_stored + 0x184)) : word)
  else ((waddr! (AddrP.f_deflate_stored + 0x154)) : word).

Lemma b2a_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw strm -> getr regs 11 = zw (szwrap 32 (cs_avail_out (ds_strm X))) ->
  getr regs 12 = zw (lh_have X) ->
  0 <= ds_block_start X <= ds_strstart X -> ds_strstart X < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  lh_have X <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= lh_have X < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x11c)) : word) m s6p_rom) (mkst R (b2a_pc X) m s6p_rom)
    /\ HREGS R /\ getr R 10 = zw strm /\ getr R 12 = zw (lh_have X)
    /\ getr R 9 = zw (b2_l0 X) /\ getr R 11 = zw (szwrap 32 (b2_hv X))
    /\ getr R 21 = zw (b2_l X) /\ getr R 27 = zw (ds_block_start X) /\ getr R 22 = zw (ds_strstart X)
    /\ (forall r : reg, reg_in r [9; 11; 13; 14; 21; 22; 27]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  ltac2:(KReplay.run1z (kr_t_DeflStored6p_1 ()) [] "#6ywp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005NS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006WS1Dg0086S1Ef2f1f0O<g009RS1Ff4O1g00:lS1G!tV%;FS1Hf5g00<GS1IQ!u`$<jS1J!uN$!us$KO1S1Lg00=HS1Mg00=dS1NQ15Q1LO2dO3O2g00>GS1Og00?KS1Pp,1p!uK%QO3Q!t;$Q1Hf6Q!t1$Q1JQ11!t+&RO1S1SQ1MQ!sz&S!sz&Q!su$@QS1T!sW$!vl$Ug00AYS1Vg00C6S1Wf!wA$O2O1!t7/7!t7-!wh%1!wk+XO1S1YO1S1Z!tD-Z!tD0DNS1[f4!t%$3g00EjS1\g00FES1]g00FaS1^g00G?S1_f5O1O2Q1]Q!s2%g00H^S1`!s>%!v;$J:S1aQ1`f6!sE$JVS1b!tk'!te&c!v4'!s%+!s?&dO1S1eO1S1fO1S1gO2S1hO2Q1\!tA$^g00K3S1iQ1Wf7!sY%jO2Q1aQ1jQ1bQ1cQ1UO2S1kO2!s],[f8O1Q1VQ1Wf!z>&l!s\&lQ!sQ1^Q1[f9!uZ%a!s2&Q1hO2O2f9Q!zWHQ1DQ1Ef<f;f:O<Q!vj$LOS1mg00MPS1n!wp-!ws%!s+/!s%22Q!x,%o!we$!s$&S!z/%!s91q!s}7!s/%pO1S1r!sW3s!tV:!sO4tg00NW!ud=O6S1u!v11g00O`S1vg00P=S1w!sV$O1!t@$7O1S1xO2S1yf<f;O;!vA%Q\S1z!v}M=f<g00ReS1{f;!z#$T?S1|!s2&UWS1}f;O1Q1Wf;O1O?!xO$Gg00VoS1~g00WMS20!sI$20!tm&O3!sL%Q!sG$XgS21!sG%1!sG-GQ1~Q1w!t'%!uO'O3O2!{e&ZDS22Q1>!s%$\g00Z^S23Q1ng00[aS24p,2fxf@!}l$<!}l11!w~-2!s5-1Q!{v$25!wY&26O1S27!wo1O1S28Q1MO3S29f>g00\bS2:O5Q!tB'0g00]mS2;f=O1f>Q2:O5!uj&Ff0O1!ut'=Q1Hf0!#3]&L!sz&<O2Q1QO3S2=!sO9Z!sO&>O2S2?Q1OQ1[f=!ti$3!sX9!~c%7O1S2@O1!se&AO2S2B!#4J$_HS2C!sjAS!s]&DO2S2E!tD$TQ1Ug00`bS2F!sc$2!tQCKO1S2G!tQ+HO2S2I!tQ%b<S2J!u=G1Q1XO1S2KO1!so+LO2S2M!tc$_!sjD2Q1RO1S2N!se+OO2S2P!se$`!se,6Q15O1S2Q!{7%cUS2Rg00d5S2S!xR$e<S2TQ2QQ2AQ!s/&D!s/&!t<+2K!t4&!s?312Q1dO1S2U!sG12H!s/'O!s/'Lg00e\S2VQ2Q!{j$3O3S2W!s/%O3S2X!{x$f<S2YO3S2Z!un,2f1O2S2[Q1HfB!s2%\O3!#>N$i201rpB1120!|d%!s$/i211RpB0121O2f0Q1mQ1nQ1qQ1sQ1tQ!#472Q1yf>f=O;!w<$!#3fM@f?Q1{f>O1Q1|!s,%}!s,%Wf>!#3W+Q1~Q20!s?$!#3M6Q21!sB%!#3H6>!#3H6!tvSAf@Q1{f?!tv%!s,$}!s,%Wf?!tv4?!tv>?!tv;?!tv5Q!#59,Q23Q1n!#3k'DQ29fBQ!#4#0Q2;fAO1!s>&!#3z2!#3W-!#3?'A!|<3!~r$Q2C!s@6!~U,Q2F!sF$!~P2!~'$Q2J!sb6!}T'!s@5!}/'!s@'2QQ!{%+!zx%Ff1O2!zu'!zp;!zk/!xGNCfBQ1{fA!xG%!s,$}!s,%W!t`$!xG1B!xG>B!xG;B!xG6!s{/C!s{>C!s{;C!s{3!yB>HQ29fF!yB6EO1!s>&!yBHE!yB<E!yBBE!yB>E!yB<E!yB<E!yB<J!yBS!wL'E!wL>F!wL;F!wL4!s]/G!s];G!s]1!x%>LQ29fJ!x%6IO1!s>&!x%HI!x%<I!x%BI!x%>I!x%<I!x%<I!x%<N!x%Y1fI!w-;J!w-1g00f\!#:fCLfKf=!#Jp&gaS2]!sY/fL!sR'fKO8!sK%hlS2^Q1n!sB%fKO4!s>%j6S2_fK!w]$g00kMS2`!sM'p!sM,lVS2a!tY+fL!vU$g00m]S2b!sz%g00naS2c!vp%2bfLg00oiS2d!#Ru$Q1yO3Q1=g0116S2e!uy$A!sw&0O1g011OS2fQ1@O1S2gO3O1S2hQ!sP'!wB$1Q!s?%!#>]&21x!wL$!wH2!tP$!v21M!v2+L!v2$Q!v,%!s=$fL!u^$Q2_fL!z_&`!sC'p!sC+!uv-M!u[+!sf$Q!ul-MQ!ug3Q!u;/O!u;4!u65!|z>QQ29fO!|z6NO1!s>&!|zHN!|z<N!|zBN!|z>N!|z<N!|z<N!|z<S!|zR!x_2O!x_+N!x_/P!x_$O!x_+O!x_/P!sV$O!x_5P!xN+P!x_3P!x_AR!x_G!tl+Q!tl$P!tl+P!tl/Q!tl$P!tl5Q!t[+Q!tl3Q!tlAS!tlD!zK>UQ29fS!zK6RO1!s>&!zKHR!zK<R!zKBR!zK>R!zK<R!zK<R!zK<W!zKS!x=$S!x=$R!x=+S!x=/T!x=$S!x=5T!x++T!x=3T!x=AV!x=E!tW%T!tW/U!tW$T!tW5U!tF+U!tW3U!tWAW!tWB!yl>YQ29fW!yl6VO1!s>&!ylHV!yl<V!ylBV!yl>V!yl<V!yl<V!yl<[!ylS!t5$!x$,X!x$$W!x$5X!wo+X!x$3X!x$AZ!x$C!tK+Y!tK$X!tK5Y!t:+Y!tK3Y!tKA[!tK@!yK>]Q29f[!yK6ZO1!s>&!yKHZ!yK<Z!yKBZ!yK>Z!yK<Z!yK<Z!yK<_!yKS!wt$[!wt$Z!wt5\!wc+\!wt3\!wtA^!wtA!t62]!s}+]!t63]!t6A_!t6>!y&>aQ29f_!y&6^O1!s>&!y&H^!y&<^!y&B^!y&>^!y&<^!y&<^!y&<c!y&S!w_-_!wN+`!w_3`!w_Ab!w_?!sh%a!sy3a!syAc!sy<!xX>eQ29fc!xX6bO1!s>&!xXHb!xX<b!xXBb!xX>b!xX<b!xX<b!xX<g!xXSbfc!wJ3d!wJAf!wJ=!sf%e!sfAg!sf:!x0>iQ29fg!x06fO1!s>&!x0Hf!x0<f!x0Bf!x0>f!x0<f!x0<f!x0<k!x0Ug!w7Aj!w7:fV!#bFOjfiQ1{fhO1Q1|!s,%}!s,%Wfh!#bF%g0121S2iQ1nfjg0134S2j!ti'JQ13O1g014<S2kg014[S2l!s8$5:S2mQ1~Q1{fiO1O2g016LS2n!s:/O7!xG$!t'+7^S2o!t''cQ2k!s%$lO1O1S2pQ!sw&|!sc%Q!sr&|!sr98dS2q!sr-!se+}!se1}!se-g019jS2r!sj$Q!$'f&!v[&1SQ1W!sS$6!sQ%;5S2s!sQ$!sH$!sD'!#Y8$1<>S2t!sA23!sA%=PS2u!wmMkfj!sg'<g01>]S2v!sK$!vf&!uy&!uA&!sQ'5!yt/!}@>nQ29fl!}@6kO1!s>&!}@Hk!}@<k!}@Bk!}@>k!}@<k!}@<k!}@<p!}@S!yd$lQ!{X3!zU'!yi'{!u:%!yi'!s5&!zP/mQ!{?0!{2-l!{21l!s`6!{,:!s`0}!s`0!{$$m!{$9l!{$&Q!z{%m!z`+l!z{&Q2t!s<2!#9>$!zqN!tK$!sb%<Q!zl-l!zl%!s,$!u$$!sL'!zl1!us+n!vU<m!vU1m!vU3n!vU<!s`0}!s`0!vU$n!vU9m!vU1n!v?+m!vU-!s<1!vUTofn!sb'!vU0m!vU%!s,$!u$$!sL'!vU-!~A>rQ29fp!~A6oO1!s>&!~AHo!~A<o!~ABo!~A>o!~A<o!~A<o!~A<t!~AXp!y~<o!y~1o!y~3q!y~<p!y~1p!y~3q!y~9p!y~1q!yh+p!y~-!s<1!y~Trfq!sb'!y~0!u<$|!s,%!u$$!sL'5!}S7r!uq<q!uq1q!uq3r!uq9q!uq1r!u[+q!uq-!s<1!uqTsfr!sb'!uq0q!uq%!s,$!u$$!sL'5!|oFvQ29ft!|o6sO1!s>&!|oHs!|o<s!|oBs!|o>s!|o<s!|o<s!|o<x!|oXt!yB<s!yB1s!yB3u!yB9t!yB1u!y++t!yB-!s<1!yBTvfu!sb'!yB0t!yB%!s,$}!s,%!sL%5!|30!u5$v!u59u!u51v!tw+u!u5-!s<1!u5Twfv!sb'!u50u!u5%!s,$}!s,%!sL%5!{ODzQ29fx!{O6wO1!s>&!{OHw!{O<w!{OBw!{O>w!{O<w!{O<w!{O<|!{OS!x^$x!x^9w!x^1y!xH+x!x^-!s<1!x^Tzfy!sb'!x^0x!x^%!s,$}!s,%!sL%5!zk-!te$z!tO+y!te-!s<1!teT{fz!sb'!te0y!te%!s,$}!s,%!sL%5!zCB~Q29f|!zC6{O1!s>&!zCH{!zC<{!zCB{!zC>{!zC<{!zC<{!zC;p+01A!zFS!x9$|!w{+{!x9-}!s<+|!x9W~f}!sb'!x90|!x9%!s,$}!s,%!sL%5!yv+tf~!tJ+}!tJVp+01@f~!se'!tM0}!tM%!s,$}!s,%!sL%5!y^?p+01CQ29!w&$!yd5!t?$O1!sD,!yjG!s[&!ym9!sC9!yp0!sI'!ys:!sh9!yv&!sC9!yy&!sC/!y|8E!y|St!v8$!xB'!t-'!xEW!v7$B!sk&A!xK2!s:&Q1|!s0+}!s0+!sX+5!y|&!tGQD!tL$!sm&B!tG6B!tG+B!tG+B!tG+BO1O5!yvAG!yv&E!yv9D!yv%E!yvPD!yv?D!yvED!yvAD!yv?D!yv?D!yv?I!yvS!x9Q!uP$E!w_&D!x9$1\g01?gS2w!sG$!vs$!sz&!s6+Q2ag01A6S2x!t1@!t#&EO1O8p+01G!si%!{T%b!s3$g01B@S2y!s\'O2S2zQ1DO!#f<2p+01H!#{>A!zD0F!zD+F!zD+F!zD+F!zDEK!zD&I!zD9H!zD%I!zDPH!zD?H!zDEH!zDAH!zD?H!zD?H!zD?M!zDO!sL%f0Q!yX%H!yX2I!yX'Q!ySIH!yS'!uW$I!yS/IQ!yA=K!#|cB!t`,J!t`RI!t`'K!sd%!t`-J!t`>L!#}5?!zy0J!zy+J!zy+J!zy+J!zyEO!zy&M!zy9L!zy%M!zyPL!zy?L!zyEL!zyAL!zy?L!zy?L!zy?Q!zyW!y2,L!y2RL!y2'N!w#$!y2/M!y2>O!#~`B!tNKM!tN'O!tS$!tN/N!tN>P!$#5=!zX0N!zX+N!zX+N!zX+N!zXES!zX&Q!zX9P!zX%Q!zXPP!zX?P!zXEP!zXAP!zX?P!zX?P!zX?U!#6SX!xxKO!xx'Q!tX%!xx-Q!xx>S!$$cAp+01R!sf>T!$$c;!y^0R!y^+R!y^+R!y^+R!y^EW!y^&U!y^9T!y^%U!y^PT!y^?T!y^ET!y^AT!y^?T!y^?T!y^?Y!y^Y!x8$T!x8>W!x8IU!x8+U!x8+U!x8+UO1O5g01B]g01C8S2!sZ$WO1g01DQS2|!s5&f>O3Q!sC/Ef!s5&XO1Q!sM%XO1f?O3!s4-!tZ3X!tZ+X!tZ+X!tZ+X!yl$!w#&~!#y{'p+01YO1O2Q1vQ1c!$a0,2S2}!wY,!sX+|!sX,!$a\8!#ez%!sM-1!sM2g01FAS2~g01GOS30!tp&YO1O1Q!s5%!sW&1S3!t'/g01HhS32g01IES33g01IeS34!sA%JES35!sr/O2O1S36!%&h$!s<+S37O2Q32Q33Q!sa$Q!s\%!tA'O2S38O1S39!s_&!s?/:!t\&]Q1^Q!so$1]Q39Q36!z-/!}sA^!}s&\!}s9[!}s%\!}sP[!}s?[!}sE[!}sA[!}s?[!}s?[!}s?`!#OFQ!zy5!u-$Q!zg=\!zgI\!zg9Q2~Q!z]+\!z]%!sj0!y\5!sO'!z:%;!z:,!s<$S3<O2Q!y\2<!y\,;!y\0!uH8]!uHI]!uHF]!uHK]!uH,=!uH,!s<$S3>!uH5>!uH,=O!{|Jb!{|&`!{|9_!{|%`!{|P_!{|?_!{|E_!{|A_!{|?_!{|?_!{|?d!{|_|!u-+!y:E`!y:F`!y:K`!y:,?!y:,!s<$S3@!y:5@!y:,?!{Z>!tw$a!twFa!twKa!tw,A!tw,!s<$S3B!tw5B!tw,A!{1If!{1&d!{19c!{1%d!{1Pc!{1?c!{1Ec!{1Ac!{1?c!{1?c!{1?h!{1_}!u-+!xiBd!xiKd!xi,C!xi,!s<$S3D!xi5D!xi,C!z`2!tN/e!tNKe!tN,E!tN,!s<$S3F!tN5F!tN,E!z7Gj!z7&h!z79g!z7%h!z7Pg!z7?g!z7Eg!z7Ag!z7?g!z7?g!z7?l!z7U!x@/g!x@Kh!x@,G!x@,!s<$S3H!x@5H!x@,G!yf0!t/;i!t/,I!t/,!s<$S3J!t/5J!t/,I!yGEn!yG&l!yG9k!yG%l!yGPk!yG?k!yGEk!yGAk!yG?k!yG?k!yG>20!#4XW!wy8k!wy'!wv,!s9&!ws2!sE+l!sE&!x#&!sx4!sF&!s&$2!sf6m!sfBm!sf,!x~@22!x~%20!x~9o!x~$!sD&!x~Ko!x~?o!x~Eo!x~Ao!x~?o!x~?o!x~?4!x~S!wX1o!wXA20!wX,g01K`S3KQ!#LI02!sg&~!$:k$p+023!$Oz;f0!$Om'!x5$!t&$7i231z!tr$3ftQ2}fEO6!st,2!$Pp=}!su0!ty%7Q!tr0|!t7+!tr04!$FS1!th,!sW$3!sq%!tc&q!#Ez+fB!tj/3!$GA3!sN'!st02!tg7}!t6+!tg05!$>K1!tg,!sW$4!tg0n!#?X+f?!tg/4!$?931!tg2!tM,O7g01L<!#z1B5flushp,2ra!#z>-,2HHO<!zx$!~N%D!sD$!yj$!sN&!%\-$JQ25O1S3LO2S3MO2S3NO2S3O!sa-^p,1SO2S3P!zO$2!$8o$!%YD-!%Zw4RO1S3QO1S3!%$>$!s$-S3!ss$TQ!t=%UO2S3V!t='aQ1^!yp+O2S3W!tB%!z+,2}O2S3X!sd$O2S3Y!tx/!xg+!|K&2!xx,!s^%Z!s^+[!s^1q!s^3!wo+!#]o$!#Dq'!sc$\!sm+]!sm1d!u0,^!sp'!$dE,2S3_!un&`O2S3a!sd0!%e4'2S3b!sd&!s:'!w702U!vk,cO2S3d!s{&eO2S3f!s{/g01MOS3g!yJ$!uV-!s8+Q3:O2!uE+h!s_/NUS3i!s_-a!s_$!s8'!|@&3!#9M$!sg'jO2S3kO2S3lO2S3mO2S3nO2S3oO2S3pO2S3q!#9|$3OQ3q!#9G@:!#9G%8!#9G727!#9G$8!#9GN!%\6%!#9G8!sC6!#9G2!sI$!#9G<!sh6!#9G+!sC6!#9G+!sC+!#9G7<!#9GQ!v{%1\Q3VQ3p!w+A>!w+&<!w+9;!w+%<!w+P;!w+?;!w+E;!w+A;!w+?;!w+?;!w+?@!w+S!v{$1\Q3YQ3o!w+AB!w+&@!w+9?!w+%@!w+P?!w+??!w+E?!w+A?!w+??!w+??!w+?D!w+S!v{$1\Q3[Q3n!w+AF!w+&D!w+9C!w+%D!w+PC!w+?C!w+EC!w+AC!w+?C!w+?C!w+?H!w+S!v{$1\Q3]Q3m!w+AJ!w+&H!w+9G!w+%H!w+PG!w+?G!w+EG!w+AG!w+?G!w+?G!w+?L!w+S!v{$1\Q3aQ3l!w+AN!w+&L!w+9K!w+%L!w+PK!w+?K!w+EK!w+AK!w+?K!w+?K!w+?P!w+S!v{$1\Q3fQ3k!w+AR!w+&P!w+9O!w+%P!w+PO!w+?O!w+EO!w+AO!w+?O!w+?O!w+?T!w+S!v{$1\Q3hQ3j!w+AV!w+&T!w+9S!w+%T!w+PS!w+?S!w+ES!w+AS!w+?S!w+?S!w+?X!w+ShQ3jg01OZS3rg01PjS3s!#P^%Vp,1SQ3Sg01R5S3tfnp+01bQ1Mg01SFS3up-0Q1~Q2Vg01SbS3vO1g01TNS3wQ!s3'nS3xQ1~f1O2S3yg01ULS3zQ1~!sE$UjS3{g01VNS3|!s;'W9S3}g01WXS3~Q3~g01X8S40g01XXS41Q!sQ&Q3}Q!sG$Q!sB$Y<S42!sB;`S43!$&i$ZKS44Q1~Q1^O2S45g01ZnS46g01[US47!sA$3O2S48O4g01\8S49O7S4:g01\XS4;!t27f3O6S4<O7S4=Q2fQ3~O1Q4:O8g01]<!sX+40O2S4>g01]^f0f2g01^PS4?Q2Rg01^jS4@O2S4AQ1G!s9%_Jf0f2O2Q4@O3dg01`6!u2%f1O3O4S4Bi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!xs$7i284__p!s4%8S4C!xA&1!#Nf%f!t~$D!x+$4E!s:&!s3$F!yz-7!s+$8S4Gf0Q3Up!%dO$3i297__arith!tJ$9i2:;liafast_de!tn%:Q1MQ!ya-!yO$Q!yW&Q3yQ!yC&Q3{!w>7Q!x}9Q4<Q!x{9Q!xv'`US4HQ1~Q48Q!y#%3SO2O3S4IQ!x|$a8S4J!sG$!yE%cO2S4KQ10Q25O1O3S4LO4Q49O7O7S4M!xd,!tF>Q!t'$Q!s~&KQ1<O3S4N!sn'8Q4>Q4B!x9%!x,%!w|%!wt%!wl%!wi+f1!#Su$f0!u1$!#S+&4O!s=&1!s=%!#Z&'1;O1S4PO2S4Q!$9#&!x-/f0Q3P!x''!wx%!wi%O:!$V;$a[S4R!t'$Tg01b5S4SQ3sO1O2Q!s>$g01c:S4T!s;$!#Zv$!sT$S!|z&UO2!sQ'!si%d?S4V!si0Q32Q!s9&!#W;,!&6q%S4WO2S4X!t%&!sv%O2Q3rQ!#4d'W!#Xa-Q3tfop+01_!y|%Q4CQ!zc%!%Hg+f<!uc1g01eG!#^>%3HWF!#iL+!#bh%!%n'+!&:7$!&6P+!w/+9!#Zi$O2!{C0!{F5g01fWS4Y!z<$xQ1~f!x/$Zf1g01g5S4[!y^$O4S4\!{o[!#4]84O6S4]!zjB!|,&g01gS!s1$!#5s$!&>{%2S4^!|&'xO2S4_O3O3S4`!{H$!|&,!|#J!s]%!{qKi2;4__x!#:j$;!|#1!|&$2!|&+1vf1!tp$!|1+!|-+1vf2!sA'!{z8;!|$,^!xX-!yR+=O4!yR/i2<1H!s1$<!|B$!{:'_Q!|82Q!|3&!#`b,!yy$y!|8&a!|8/_Q!|334X!s_/!sT%O2g01h6S4b!tG-T!|S'1!#e#3!s842@O1S4c!|y'!$#w$!s$2S4e!tS+1!&;u-!&Ah1!s;-!sx'!su9f!~&0!u,-q!~p/1qQ!~Y%g!~Y2S4hf!#nf$iDS4iQ4hO1Q!ux0_Q!u%-4f!vV5!sO,!tB-4g!w#7S4jf!s6$iQ4j!}t$jT!#jad!#i{$!sN%!#ja%!s3%!w$$!#lk$2p+02H!%KSNp+02\p+02[!#p8%ZO!$Gi%!s0%}!s0+W!s0&!&/,$!#me'\!%C+D!t,$!v@$!#qI-!$BN$7!ss3!%8^8!si4|!si>!%/X8!si4}!si3r!si+!%#r6!sT'!%#u+!sR$!sI$!sE-!$y%%!sB83!sB$!$khO2]!t`&!sk+!$p{12[!ww+[!ww+[!ww+[O!%KYKp+02`!#M9%^!#M98]!#M9$^!#M9O!$Aq$!#M99!sC5!#M93]O!#M9?!sh5!#M9,!sC5!#M9,!sC'!#M97b!#M9Q!z?+^!{wI]!{w4]!{46_!{w?^!{w4^!si9!{w=^!{w4^!{w6_!{w<^!{w4_!{[/^!{w1!sB4!{wW`!t`&!sk+!{w3^!{w+^!{w+^!{w+^O!%Ld:!t'$!w6?_!w64_!w66`!w6?_!w64_!w66`!w6<_!w64`!vr/_!w61!sB4!w6Wa!t`&!sk+!w63_!w6+_!w6+_!w6+_O!%MEIp+02d!#4,%b!#4,8a!#4,$b!#4,Oa!#4,>a!#4,Da!#4,@a!#4,>a!#4,>a!#4,>f!#4,Zb!{$?a!{$4a!{$6c!{$?b!{$4b!{$6c!{$<b!{$4c!zd/b!{$1!sB4!{$Wd!t`&!sk+!{$3b!{$+b!{$+b!{$+bO!%NG8!t%$!vI?c!vI4c!vI6d!vI<c!vI4d!v,/c!vI1!sB4!vIWe!t`&!sk+!vI3c!vI+c!vI+c!vI+cO!%NwGp+02h!~I&f!~I9e!~I%f!~IPe!~I?e!~IEe!~IAe!~I?e!~I?e!~I?j!~I[f!z;?e!z;4e!z;6g!z;<f!z;4g!yw/f!z;1!sB4!z;Wh!t`&!sk+!z;3f!z;+f!z;+f!z;+fO!%Op6!t#$!u\<g!u\4h!u@/g!u\1!sB4!u\Wi!t`&!sk+!u\3g!u\+g!u\+g!u\+gO!%P?Ep+02l!|o&j!|o9i!|o%j!|oPi!|o?i!|oEi!|oAi!|o?i!|o?i!|o?n!|oS!yN'j!yN<i!yN4k!y2/j!yN1!sB4!yNWl!sp$!sk-!yN3j!yN+j!yN+j!yN+jO!%Q/4!s}%!tj-k!u-1!sB4!u-Wm!sp$!sk-!u-3k!u-+k!u-+k!u-+kO!%QPCp+030!{T&n!{T9m!{T%n!{TPm!{T?m!{TEm!{TAm!{T?m!{T?m!{T>32!{TS!xx'n!x\/m!xx1o!sB/n!xxY30!sp$!sk-!xx3n!xx+n!xx+n!xx+nO!%R7/!sx%!te-o!teZ1!yV%!sk,!te3o!te+o!te+o!te+oO!%ROD34!z]%32!z]831!z]$!sD&!z]J31!z]>!sC6!z]3!sI$!z]=!sh6!z],!sC6!z],!sC+!z]86!z]S!xW$2!xW-31!xWZ4p+033!sk&2!xW532!xW'!s0%}!s0+!sX+!%ROW35!tL$!sm&3!tG63!tG+3!tG+3!tG+3!%4|C38!yv&6!yv95!yv%6!yvP5!yv?5!yvE5!yvA5!yv?5!yv?5!yv?:!yvS!x9Q7!vf%!w_%5!%RO%!%Kp$37!vn$!su&!s6+!%<`K36!%<`%3!s'$7!{J&b!s3$!%6f<39!%R3M!tb%|!s0+}!s0+W!s0&!z$C<!z$&:!z$99!z$%:!z$P9!z$?9!z$E9!z$A9!z$?9!z$?9!z$?>!z$O!sL%f!%R3%39!yA2:!yAR9!yA'!w;$:!yA/:!yA><!%R3K3;!t`R:!t`'<!sd%!t`-;!t`>=!%R3K!t`%|!s0+}!s0+W!s0&!zyC@!zy&>!zy9=!zy%>!zyP=!zy?=!zyE=!zyA=!zy?=!zy?=!zy?B!zyW!y2,=!y2R=!y2'?!w#$!y2/>!y2>@!%R3i3>!tN'@!tS$!tN/?!tN>A!%R3I3?!zX+?!zX+?!zX+?!zXED!zX&B!zX9A!zX%B!zXPA!zX?A!zXEA!zXAA!zX?A!zX?A!zX?F!#6SX!xxK@!xx'B!tX%!xx-B!xx>D!%R3D3C!sf>E!%LyG3C!y^+C!y^+C!y^+C!y^EH!y^&F!y^9E!y^%F!y^PE!y^?E!y^EE!y^AE!y^?E!y^?E!y^?J!y^Y!x8$E!x8>H!x8I!%mR'3!%mR'3!%mR'3FO!%R3$kdS4k!#EUB!$28=Q2p!$>8$g01m3S4lg01m^S4mQ2p!&T4&!s%/pO1S4nO1S4oO1S4!s5$qO1S4rO1S4s!$?O%!$?B$8O1S4tO2S4ug01n6S4vg01n[S4wQ1~Q4mQ33Q1ag01o:S4x!tY$cQ4?Q1!$FB$Q4sQ4t!s7&!so%yO<!$HH3!$?a%!$?\'!$=S@Kg01o\S4z!$>O%!s~%{!$=c%!$=a:Q4uf0!$<-$O4i2=7!$J;%!s9$=O>Q2b!wE%g020CS4|!u:$~g020`S4}g021<S4!$>0$~O2S50Q2pg021\Q1D!wy%2sp!w~1O6S51g022iS52!s`%Q1^Q1^O4S53O4S54O3g023IS55!sF&54O3!z3%1\Q1]!$+v'g023fS56Q1<f0O2S57!wp%57Q3XO2O2S58f4f1!'^N%2S59O2i2>2Hx!{H$>!s+$2Q1=Q58!{40!%oK1!sQ$!{4$!zUa4n!$G-&lQ4mQ4nQ!ys+!'MO$!'[B$5:!x/%5;Q4vQ!yn1Q4xQ4nQ5:!yX&5:!yi,!y^e4!sy,zQ!yVE5;!yV,!yK4Q!yF'Q4}Q50!u+$1Q!xR%<O3Q!xM,<!xM2!#}>&!x>/Z!x>%=f6f1Q59!#4R%!x0/=!x00M!x0zo!x01o!x0,x!w{&>!w{:o!sI$!~f%x!w{o_!wsJ>!wsOo!ws,?!ws0?!ws2q!ws6\!ws%@f8!ws;@!ws0O!wszq!ws1q!|}0XO1S5A!w{&B!w{:qQ5A!|x'A!|xuA!|xLB!x'Oq!x',C!x'0C!x'1!%,V'!x'/d!x'%Df:!x';D!x'0Q!x':g024PQ1D!x&/!#8]3p,2HLO8!%2:%!%-H,g025_!sdL]Q1!$0k+!sc$6o!scRo!sc-8?!scK3W!uy$Q1Fp+03!'-Z%!#BQ$!#BN$W!'\=%4t!']_$5EO2Q1Op,1S!#CH0!sU11c!sU&F!sU$Q!&1>'!%6X1!$ph$!s$$S5GO2S5HO1S5I!t$>JQ3QO1S5J!t0&K!t0%!%7a6!$PX,!%7Q55LO2O1S5M!t;@1oO1S5N!t;&O!t;%1!'oZ1!s%4!'f^&!t?1P!s,%!u5$R!tDA1Q!%kY%5!'dD%5T!tI,2Q!sq'UO1S5VO3!sn<2Q!$tl$S5W!sn&XO2Q5M!'];&!#oGBY!#K@%W!#K@8V!#K@$W!#K@O!'8$;!sC9!#K@3V!#K@@!'81;!sC9!#K@,!'87;p+03!'8:R!wX/YQ!|FBZQ!|8$!{_7ZQ!{I$!ze7ZQ!zO$!yb7ZQ!yG$!y24ZQ!xo5!sa2[!tZ=[!tZ=[!tZ=[!tZ:[!tZ3!zIA]!zI&[!zI9Z!zI%[!zIPZ!zI?Z!zIEZ!zIAZ!zI?Z!zI?Z!zI?_!zI^]!xL=^!xL=^!xL=^!xL:^!xL4!s_2_!t==_!t==_!t=:_!t=1!yaAa!ya&_!ya9^!ya%_!yaP^!ya?^!yaE^!yaA^!ya?^!ya?^!ya?c!ya^a!x/=b!x/=b!x/:b!x/2!s]2c!sx=c!sx:c!sx/!y#Ae!y#&c!y#9b!y#%c!y#Pb!y#?b!y#Eb!y#Ab!y#?b!y#?b!y#?g!y#^e!wj=f!wj:f!wj0!s[2g!s[:g!s[,!xEAi!xE&g!xE9f!xE%g!xEPf!xE?f!xEEf!xEAf!xE?f!xE?f!xE?k!xE^i!wM:j!wM,g029N!te$!%V%$R!#_N$:jS5Y!$nN+^O2Q1^!$d,&n010!s#$20000S5Z!#O&%ZQ1cO2O2g02;G!sz2Q!su/xO2!$dy'1^!su3[!su&[!su,<b!v%$!#T6'+03jp+03KO5g02>6S5\!$;:$3k!#Jn,4dO1S5]O2S5^Q4s!wQ&j!#fj$2?8p+03l!sz/kp+03LO5Q!su+l!#Ke41Q!%B[%1O1S5_O2S5`Q4o!x:&k!t+&@I!sh&mQ5^!tH&lO1f1!%-ub=!$|EI5Q46Q!%-g15]O2O3S5a!%,NOS5b!t}&!%2$&!$|3$!vx%cO!%,$5S5d!%20'p+01cO!%&I/!uzc!%0BJ!ut$5aQ4{O3!%#LO!uo%!ul'!%/~%Q5cQ4tO!$~p9!%/l+!ug6O7!yi,!y#$4o!y&,!yF$A!sE'n!$Ki:3!$Fq%e!ss/n!%_t/!#\A$e!t+$i!s\,O1O5!%gv%!#4~%y!s/&!%lJ&3n!{4%fO2!#6'%nO1O2O!%h=$!#7O=43!#7O$41!#7O3RQ1=g02BhS5g!#3^'CES5hQ5g!tQ$`p+040O1!v%%40O1O2S5iQ5QO2Q5g!u:+!s@$1S5jQ2yQ5QQ5i!#5L$!wZ$iQ5jO2Q5Q!#3M2k!t2$V!si/!uR%!t7'lO2!+=W6!%%S16!~J'!s$,S5m!#TA%n!sg:!s+'!+=v55o!sb&p!u#1!vc,!#:nI!uI%!#:n45k!#:g5f1!#:W65i!#:P;!t+6!#:P+!sC+!#:P645!#x8P0123!x}+3n!x}'!z@%!zr$!{1'oO!x2$~Q5l!yd&cS5qf2!yG$g02DES5rQ1a!s8&Q1]Q5Qf2!yc$!s:&O3Q5gf3!sF%2RQ!sV%4!s6$S5s!sY&4!#ELA49!{\&7!ww$S5t!{_3Q!{Z'Q5hf!tN$6!z{%f7O2S5uO2S5v!{$$f7f6O2S5w!{%6xf5O2Q5nQ!yC77!yCP!{,%3S5y!yF4x!#A/=!#3/2!sn&2!s|-2!#AK7f7!yq=6!yq?6!yq?;!yq=S5z!yt5f1Q1af5!#3X%qf5!wK&!w8${O2!xn&5Q5{O2S5|!xn${f5O2S5}Q5g!s@&O3Q5v!yE,7!sl&8O2S5~!z#&~f7!yLC=!yL&;!yL%60!yL<f!y0$;f:O2S61!y0562f9!y0=;!y0P:!y0&6!#3P362!y0O!sn$S64O2S65!t&-!y6:;!y6=:!y6?:!y6??!y6>66!y6;8!x>&9O2S67O2S68Q5qQ32f:!s:%9f8!yB'Q!s3&1]f8Q6!wK$g!s:&O3!s2$1!sZ%:!yF+Q32f<f;O2S6!x@$Q1]f:Q6;!yECA!yE&?!#<I7f!xm8S6<!sY,O3S6=!xsI>!xs'>!xs332f?f>O!xyP!st$S6?O2S6@!t0-!xy:?!xy=>!xy?>!xy?C!xy?A!xy:Q32f=f<O2S6Bf;!#9K$iS6Cg02EJS6Dg02FRS6E!#B\$4>g02GXS6Fp+04@g02H\S6!&C5$TQ1~p,1S!s0%Q5H!s/&!#C2'!s5&!vW1=!vW%HO2S6I!sI'[!s@&!s6'_!s62`!s62i!ss1JQ2VQ1~O!+OC%!s$,g02I9S6K!s0$J@S6L!$5B$!sr$1}!s0&g02KMS6M!s5,LmS6N!t/'4g02NMS6OO4S6PO3S6Qg02OQS6Rg02PYS6S!$4g6!s%X4sO1S6TO1S6UO1S6VO1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fO1S6gO1S6hO1S6iO1S6jO1S6kO1S6lQ5]Q4oQ!uG5!sF%mO1S6nO1S6oO1S6pO1S6qO1S6rO4S6sQ2TQ6DQ6RQ6lQ5_!sp,!sK%tO1S6uO4S6v!sP%g02QaS6wQ2Yg02RiS6xg02S[S6yQ5!uu$zg02TcS6{Q4Pg02UkS6|Q1Ug02W3S6}Q6uQ6rO2S6~O2S70O2S71O4S72!tY-SQ!u%$73Q4t!ta-tO1S74O1S75O4S76!sX'wQ4@Q6xQ!tB$Q!t=$Q75O2S77O2S78!s?/g02X;S79Q6}Q6yQ1^O1Q6~O2Q6yQ5QO1S7:!}C$7;O2S7<O4S7=!t6,!ul$YCS7>!t;19Q75!sm$O2S7?O2S7@!sG06}!uK$oO1S7A!s1$pO1S7B!sW%CO2S7DO4S7EQ2VQ6DO1O3S7FO3S7GO3S7HO3S7IO3S7Jg02Z5S7K!~J'!#Nu-!|1%!s0'f@g02[?S7L!}V11~Q1G!s9,>O1f0O3!#Fp%!$+O$!#R^@!#R<@8g02[]S7MQ48!$'MA!#R4$S7N!tb+f0!tZ%1!s>$Of0!ts&?O1O1!#Qq-g02\DS7P!uN/!%WV$vQ4tQ33Q4!&?t$2S7!#HU$\dS7R!sU-7Q!uc,!#5q$3vg02]GS7Sg02^3S7T!#IF$^\S7U!uR$nO2S7VQ!s?$Q!s:%2!'n@%2S7W!s9'lO2S7XO3S7YO3S7Zg02_ES7[O2!vu'O3S7\!$/Q+Y!t+$!$/W$f1Q4ZO4S7]!#VoC!wN@!%X'$!$;K%2S7^Q4z!%`8,0Q1f!tV%_!wl&S7`!#Wg'!%Z3Q:!y&CQ46Q7^!t7+a!%Y=-!sz]!uF2:!uF%b!t5+cO7S7dO8!#YNG;S7e!xz&1af!+qQ$S7fQ1\Q4FQ1]f1f!yd$gO!&IN+!s8%h!#OC$1kO2S7iO2S7j!#=v'!#Z+0;S7kf0!#;b%?!}c+!&-N$48p+049!%Yy0O3O6O8Q22Q3w!+L8$7lQ7l!#?`&?Q7lO1S7mg02`1S7n!~u&?!#AZ$g02a1S7oQ!#>J$AQ!#>EP6@!#>'/>!#>'1>!#>'1>!#>'4!#BQ$7p!#>':Q6KO3Q!#=y'>!#=y'>O1Q!#=t$!s0$N!ss'4Q6OO4S7qQ6!|t$r!#`~$7sO1Q4oO4g02b5S7tQ7lf0O2S7uO!+R{%g02bWS7vf0O1Q7oQ7qQ6rO2O3O2i2?2bs!xt$?O2eQ!#B$+Q6PQ6sO4eS7wQ6CQ6DQ6QQ6vQ7IQ!#7&-!#eA+!#49$!s0'fAQ!#6}%!sB,!#6}'!vS'!#6}37NQ!#5R$!y>'!#5R0Q7P!sv-7QO2Q7R!s80!#504Q7S!#4e0pO2S7xQ!#4P$yQ7[O2S7z!#4N-{!#4N'!#49b!}a$!#3n,|!#3nZ!#h%D!#3k'!sSA7^Q46!#:?+O7S7}!tc+!#39N!$Nl%Q1af0!#39$80Q1\Q7hQ1]!+nJ%8!s'$2Q!~u>83!#;1-!xg,p!~u-S8!~x:!~p/7mQ!~c3Q7rQ5_O2!|0&Q!{y,Q!{t1u!{t%!{n<vO4eS85!{n,72Q7H!{G&!#dh'!#?j/O2S8!%x0$]Q7Pf0Q4QO2S87Q5U!#_K&S88!si&!sP'f0!sE09!$D_%2yQ6H!#K>+O2S8:O2!#>v%<Q8:O3S8;eS8<Q8;!sZ,!#4J+!#Nz+2S8=!sa+?Q8=O3S8>eS8?Q8>!$Js&!#4r&!}6$S8@!sW/@O3S8AeS8BQ8Ag02cTS8C!&V814!'SW$2S8DO1S8!#nc'3Q8D!s>%FQ8CQ38O1S8G!sD'9O2S8Hg02d9S8IQ1cQ3LO2S8J!$CZ%1cO2S8K!sU'L!#tD$1^Q3M!#lm,000S8L!sK&!sY%!$Z^$2daS8N!s}%f1O3pB0000i2@2Ha!w7$@S8OQ!sS$!t1'!s~/!sF$PQ!tg%1UO2S8QQ!t\+1U!t\+1k!t\3R!s|&!tL%1U!tL,!tF'S!tF0!sh0!sF$T!tF'gO2S8U!tF-g!tF,h!tF3V!tF1g!tF5W!tF1h!tF3X!%q@,!#6P5g02eES8Y!s1&n!s-%fO!#BX&8ZQ7VO3S8[Q7yO3S8\Q!#D918]!#D92!s+:!%vS$4O2S8^f4!#D`&O4!s203!s2-2!s2-!$Mi'O4S8_!#E3f:O2S8`Q7Mg02fmS8aQ!#8<%^O3S8!#Bf'8c!#8>C!t;F7O2S8dQ4zQ!t6&!#y2$QO2S8eQ8`O3!t>+f!#9V|8d!#9V'!%z$86O6O7S8g!#xZH8bQ46!uA'!|]$h!u<+iO8!#9~Ji2A4__x!#?+$Ai2B4__x4!s4$B!s+$8!{%3!#4x$3Q2yf0!#:C$jO3S8kQ1a!s<$!#n-%O2S8l!#Fm+!z8$mf6O2S8nQ1]Q2yf3!s<%o!#7Z%!#;#/!#;,1!s+$A!s+$B!s+$8f0Q1afI!#Gb$8pfJfI!#7M%I!#;M'IO1f:f@p+04AO8!#;I$i2C8__sat17!#zp$Ci2D!s8'!vE%Di2E!s8'!vQ%Ei2F!s8'6!s8$Fi2G!s8'7!s8$Gi2H!s8'!t:%Hi2I5cstr!$V/$Ii2J4cstr!s4$Ji2K6heq_ai!s6$Ki2L5heq_l!s5$Li2M!sE$hv!s6$MQ7PQ86!#;L%qQ7R!s4%!#C6?!#P~'xQ7XO3S8rO3S8s!#3K3t!#3K+!&&<C!#Ba~4!#ON'8u!sVB!#Bd0S8vO7S8w!#P%C!}]F!#4'+x!}8Ez!$&a,7!#D&K8y!ww&80Q8!#Oz+Q2yf2f3O2S8zO2S8{Q1aQ8z!xb$!|/4!#D0,|Q!#Cf2S8}O6!#eb%8!}&$~g02gPS90!s9%!yM&!$^x`5Q!$oM'1UO2!#ZQA!#<U&UO2!$_$&!s+$=S91!{+0!zMr!y+ag02h^!|R$_O2S92!y90!y6G!#L'+93!y9N94!y95g02iAQ1hO1S95Q8z!#@I$8z!,IB%!y7<96!y734S97O6!#H%$Q8~!yx$!#9<$98e!s=$oQ6PQ71O2!s1&6zO2O2S99!#IR272O4S9:eS9;!#IU,6Q7G!#RE/eQ4of=Q6Jf?!#I&$f=Q!#9C&Q7p!#R#,!#HS$!#Gv$8BQ8AQ8EQ8FQ8GQ8HQ8JQ8LQ8OQ8PQ8QQ8RQ8SQ8TQ8UQ8VQ8WQ8XQ!#5c78Y!s+$ZQ7WO3!#5e$9<!#5`29=!z9N!#4OB!#cN/!$7FH8!s[$!#5\&!yAIQ!#=,-1f0O3S9>!s5+!#s80!y$&f0fI!#Kl+IO1O1S9?f9!$7J/C!s+$D!s+$E!s+$F!s+$G!s+$!&7C$I!s+$J!s+$K!s+$L!s+$MQ7Pf=!#V_&!s0$!#gFG!~C;d!#Sh/!v4A!v'$\Q4D!#S`%!,Ri'4F!#`,%kO2S9@!#Hz/7f0f?p+047O2!uz-!#S1NoQ7qQ73O2Q4t!#S9D75!#S9@76O4eS9A!|b-=Q7F!#RN%6J!u\$aQ87Q7P!#87%32Q2yQ1^Q8=O!$2;$S9B!$=4%!#Rr&!sf&!sQ,6!sQ+C!sy&7PQ7p!~p%87!s^2!tF'f0Q7PQ9B!t&7!so,pf0!sB+!~4k1!#M`8Q8[!~F4xO3S9D!#]>$9EO3!~K4F!#MR2Zf1!#MWA5O2S9Gf5!#M3,!s2-S9H!#Mf-S9I!#Mi-O4S9J!#MSf4O2S9K!#3f/S9L!#M@f1!&H@%S9MQ7M!#ME&^Q7^O3S9!#@x&S9O!t;`9K!#NJ+8eQ9MO3S9P!t'+Q!#6'K4z!$FQ%!tw&5Q9NO3Q8e!#O8'!#LwL!s+$A!s+$Bi2N4__x5!s4$!#si$!#Lo4!#6h$R!s5&5Q8zO3S9SQ5|!#Lx$!|r+2yf4!yO%T!|{+!#L_TNf0!#LR:Q9?f9f:f@!#LR&!s+$!#7fbQ9C!~d%7R!s1%!}z[IQ1cQ4PO2S9V!#Yp+4P!#Yp'!$J]/000S9W!#Yp/4P!#Yp39X!#Yp/!$KG1@S9Y!#3B-p-0!#Z#@!#3<,!#wU$oO2S9ZO3S9[Q8s!#3B3!#3?'!#X\D!#WiD!#VsD!#Uj,!#N2Q!#Vh87O6S9\Q8v!#vKE!#NtE!}918b!}9&S9]!~2+^!~pB]!#Ma5!}pW!s+$8i2O4__p!#9r$O!xl68kQ8lQ8nQ1\f8Q1]f4f!$f%+!yh$9!#bo%9U!#N=8!#WLI!s+$O!'>9+!}s$K!#6a$_Q1afK!#?u%`fLfK!sF,!~;&KO1f<fBp+04Cp+04EO:!~@Mi2P!#W6&!sV%Pi2Q!s8&8!#N@$Q!s+$!~d<O3O6Q7PQ6J!~h+!s1$!~hZ9VQ9WQ9XQ!}TD!}WEpO2S9aO3S9b!sH&9[Q7ZO3!}b+!sf19aQ8r!}~4O3S9c!#dp7!#>,$3O2S9d!#>,/!sM'9I!#dQ-O4S9e!~iC!#=:a!#=&-8dQ7^!#c>+9!#3IC!#<D,!#ZUs9K!tV+gQ9\O7S9h!#4_p8O6S9i!tZA!#w?$!#e<'S9jO7S9k!#57C!$+\H!#4I4!#4KYN!#4Q$!#4I;1~Q!#?;,2yf3f2O2O3S9lQ5|!#e#+6O2f8O2S9mQ1\f:Q1]f5f6!#TS$n!sM,5O2!$O7$!#4tC!#?gC!#5$19_Q!#4d&!#4Z&!#4n-!#Pl&!%1&$9of;!#4x1<S9!&nw$!#@=LP!s+$!#4cF!#M$$9CO2S9qQ!#^4$9CQ!#\X~!#\XbQ!#\K$!#;{'!#;xF!#\K'!#\HL!uq'!#bX,95!#Ow,z!#Ez'r!#;H%r!#\NA!#\K3!wF+6JO2S9s!wF&6JQ91!#91BIQ1c!tY$U!$ow&O2S9tO2S9u!#Dk+9t!#w]+bQ1c!s7$S9v!#Dv2w!#Dv/9t!#Dv4x!#Dv/!sh0!sF$y!#QRF!}}:!#9P+!#8jf!#82f!#7>D!#6/E!{&E!#^5+7|!#6/~!#6/,!#5t$9mQ!#5S'95!#5S+!{#8!#5S[Q!#4gy!|G$aQ7PQ9s!#rG$9z!s4$q!s4&{O2e!sH$!#et$8O2S9|!s4'<O2S9}!#\85=O4eS9~!#\8,!$Ib'!$8q&!#m?$:O2S:!v{%a!#\E/7pQ8=O2S:1!#\=%S:!#[c532Q32Q6J!#n0$:3!$fn&gQ:3!$4O$:4!#Rn$Q4Q!#Fu$:5!$ZL0O2S:!$1A$!#\Q%!$YG'6?!$Y,-S:7!#]o;8:!tG,8:!tG&8Q1^Q!t<79!ue&32Q:1!u$-!$Bd%::!s_9!#]p,5q!uV'!$]t%!s4'1]Q1hQ:3O2Q:4O3Q:!$^@/Q8@!$3&+!$Bo/O2S:;O2S:<!sn0<!#5I$!w+%!#<M'AO1O1S:=!sr,A!sr+A!sr%>O2S:?!$dv%1!uF7S:@!$sC$!$s#-!t$&A!w>&!ss&B!vB-B!vB&C!vB9!$\1+!t},@!s{%D!t},@!t}+@!t0%EO2S:F!vo&q!t4,G!v}'B!v50BO2Q:CO3S:H!$vE&!u8'B!t;%I!u8&BO1O2!ss&J!wQ,!sX/C!sX%K!sX&C!t`%L!s[&M!tB'LO2S:N!wT6E!sf%O!uU,E!uU+E!ss%PO2S:Q!%+p$!w82!sd&R!tL&!sW&SQ:@O2S:T!vn'!sY/D!sY%U!sY&!$8+$:V!u#&W!$9G%:SO!$98&DQ:SO3S:XeS:YQ:X!$:L2F!t~+F!sr%Z!sa+GQ:ZO3S:[eS:\Q:[!$:L2G!tZ%]!sW/]O3S:^eS:_Q:^Q!$:G4!+Xb$2S:`O1S:a!#<u%33Q:`!s>%b!#gH\!s%+!#Oq2[Q8\!#g54:!#Oo88^f2!#g5;8O2f8!#P',!s2:!#PE,!sp;7O2S:d!ss<!#Q8-3!sY&6O2S:eO4O4S:f!#g~fdO2S:g!#g~0:!#>pD!#g3`!'/1+1!-Lw%O2S:i!#RI/9KO3S:j!#vJ2!t=XH!xq$MQ:gO3S:kQ4zQ:i!t$3!siF!%2h'9NO3S:lQ45O3S:m!#hc+:j!s:$!#hX/!#A:Zi2R4__x!sL%Ri2S4__x!sT%Si2T4__x!#AX$!$Rc$!s%8!#Pa$f0O3S:n!s5&7!#i,$:o!s6&9Q2y!#PV$S:pO3!#59$f9f8O2S:q!$qc$!#5L%f4Q:pO2S:r!#4{,f7!sQ%s!s:$!#^tY!#BK$R!s+$S!s+$Tf0fPfRfQ!#5>%QO!'{~+4Q!#3~$t!#4f%Q!#^|'Q!#Q>-!sL&uf9f:f;fDO<!w>$!#jJei2U2H!#>L$U!$s]$!#8t$VO2S:v!#Q#/!s%+!$RA,!#3s4!#sF':w!#\]+G!#sQ1:x!~Q`7_Q46Q!|b+S:y!|e`:l!$-j0:z!|ZI!|>2!#gk%NQ7bO3S:{O3S:|!|O-!|KY!wC3!wf%8o!{3'f1!$/s%h!{E/2!sH$S:}!{E+:pQ:5!#Rh>!{05f0!zp&G!zp/!#;p%!$]d&G!zp+GO1Q:]f2f6O7!z]-:!ys,i2V1bn200212V000010211000!s'$i2W2b!#fY$W!s+$Vi2X2H!'Jt$X!z[/FO2Q:GQ:HQ!#AB':MQ!#@c':Q!ua$Q!#?\%:WQ!#>l$!#>7$!#=d$:aQ!#=5C!#fq<!w[3!#||D9H!#|Z/;0f3Q8^O4O4!{pC!#:c~!|\/l!#:@f:gQ4zQ!#{V+;1!su+9\O8S;2!#SSe!#SJ8S!y4'}O2S;3Q1af6Q5uO2f9!#S<^f0!#GQ5S!{j$;4!#EQ+S!#EQ'SO1O2S;5O2S;6!zG$S;7!#GT2!sg&8!|o&!sZ&9!#9o%fTfS!st,!t0-;4!#bh$fJ!#pZN!s+$!#TtG!#8V,:v!|Dq!wy3!s%%!#F63!#9+,!s+5:df7!#Dz,7!#E:;!#E0$!|h~!|h+!#9qD!{i-!#BxE:lQ:{O3Q4zQ!#93/!|Cb!-Sg$S!wK:nQ:o!|L'pO2Q68!#6H&r!{#&:!s4$s!#998!#AOUf0!{J%!{d'Q;8!{W?>fJO;!uc$!{W|!#:5;!sO$!#:/%!#:%+!sUHQ7PQ:!$f;%;;g02i^S;<Q8!%RQ01~Q!$zs-!'TQZ8uQ4]!#7eE!sd:vQ7c!$&0D!$O}H!$yB'!#A/Q8S;=!'T,-Q4Ff!$$g%81Q9@!s1&!$P%&!$@l$!z?@8S;>!#7h$!z%%?O!#^Z$!s5/!#7:&!$i#$;?p+045p+046O!tw%!#m2&2S;@!$#:$!#`h$:3!#b0&;AQ;<Q:!$>$e!$#6G!#~u/!$X<'X!$xj%!$#$97y!$#$6;B!#lV+J!#lVe!#6/C!#lVf!z[:!#|SH!$K$+7S;C!{WC!#7Y@5!#Ap0!#K+F!|%1!#mq~!#mq$S!#mq%!#|V&6f5O2O2S;D!$2N+32!#}D$6f7!sB%E!#Jj$;E!|r9!#A}U!s+$!$2j2I!#A,$FQ!$cI<!$=u'p+04Ap+04C!#R[lO2S;G!#x?'2yQ6I!$v#-O2S;Hg02jlS;I!$vC2;J!#oW%!#o#$@O2S;K!s4'DO2S;L!#o55EO4eg02lHS;M!#o7$O2S;NO6!s$,g02liS;O!s^/!%;O%sQ7JO3O4S;PeQ;Pg02n0S;Q!sB$!t6'?Q7qO3S;R!s[&7E!s/'!%<>&!%=W'!%>:+v!t0,!%;O'O3S;S!s,%TO3S;UO3S;Vf0O4Q!tk+?Q7qQ;VO4S;WeQ;Wg02o>S;XQ1GQ!%mv&4BQ5EO2S;Y!&/_<4BQ5FO2S;ZQ5IO3S;[!sG6KO2S;\Q5MO3S;]!sG6OO2S;^Q5RO3S;_!sG6TO2S;`Q5VO3S;a!sG6XO2S;b!t1&c!sG52<O2S;d!-v4$;e!sG6!xh$f!%L}+;?O2S;gO1O3S;h!sW6>O2S;i!%N:+!+9M%S;jQ3uO2S;kO2S;lO2S;mO2S;nO2S;oO2S;pO2S;qO2fXQ;XQ;[Q;qfT!s1$]Q;pfP!s1$_Q;ofL!s1$aQ;nfH!s1$cQ;mfG!s1$eQ;lp+04<!s4$hQ;kp+04;!s4$jQ3up+04:Q1MO4!s$3!uC,!xI$Q!%5F'B!%5FQ;gQ!%5F-?!%5F1?!%5F1!s6,8@!%57:S;r!%5:1!&f9'!s0$!%5:$?!%5:'?!#TD$s!%5=$;tQ6l!%QT2;Z!u[&;tQ6SQ6mO1S;u!sL4\!sL,79Q6lQ6yQ5L!#39$vO2O1S;w!sW0^!sW-:!su4`!tC-z!sD4bQ!ss2d!ss-3!sU4f!sD-A!sD4i!sD-B!sD&3uO2!s$3S;xeQ;xeg02oYS;yQ;t!{2&TQ4~Q1~g030aS;zO2S;{Q!&Xn$;zQ4!vt$4Q2TQ!s=/1cQ;u!s=55JQ;v!s=6NQ7:!s=6SQ6z!s=6W!sk81LQ73!s=6SQ7A!s=6ZQ7BO4Q2VQ;{!z%5O3S;|O3S;}eS;~Q;}Q;XQ1\Q3PQ1a!&Ec4!s%~!s%j;O1O1S<!%lD$!s$-S<!s72!sG52O1S<3!sLA!s$CS<4O1S<5O2S<6O2S<7!zb$!#@:&5HO2S<8Q1aQ5HQ!sM%9O2S<:!sM&3bQ1a!#3i+!sH%;O2S<!+[r-^!#3s%!#}N$<=!#JA+@O1Q1JQ!uB%>O2S<?O2S<@!sc1!#~3,<A!sc$!s8'Q!s[%BO2S<C!s[1`!s[-D!s[$`!s[1EO2S<F!s[0:DO2S<GQ1aQ:D!tg$3O1S<!u|$IO2S<J!#8v$<KO2S<LO2S<MO2S<NO2S<OO2S<PQ;XQ3PQ<!$uO&!+$M'!%}$&27O!%}$~!%}$;8!$vB+!wm%Q!#an&<R!#G<G8S<S!%}-,af!x^'T!#Ep38S<U!%}'-!uj3O4S<VQ;XQ<:Q<O!s/$8Q<9!v%c!#JtV!$uT$!#3;1e!|0/WO!$9a14<!#xOK!$~#$!%3:'!%/j$GO2O3S<X!#\`'!wCIY!#K;&!zl$<Wf0O2f1!$-^%^Q2yf1!t&$S<Z!$?B/!wY+[f0Q3N!&W@$+02;!zFq!wC:<!zUE!+,QU<XQ4zQ!{%+!vaK\!va+f1!%Bc$!+,4&aQ<Z!{5$!vW7]!#Ma$<W!vZ$O2S<^!vd;O4S<_!{7$<Q<N!~k$bQ<;!~k3e!&,A+!&0rt!wPZ!+;`1cO2!&11%!+;:,<!%Y5+!#3<La!w<1!+:]%c!+:]+<bQ!#3K8cf0Q3b!vJ?O4S<d!w6$@Q<M!s/$=Q<?!w62!#9f'B!#]%0B!%KD%!wF~!wF/7|!$}6M!#7T+>!%-p'S<e!w;Kf!w;/80!{J$f!#;A$!w07g!#V++!v8'!vDBO4S<h!w7$CQ<L!s/$AQ<B!w@3]!#=C%B!#Vg'!t%&_!t%-<!wG>!$%:0!%TUD!%`p\]Q!%`C/<e!#d~Q<i!u%-fQ1\f3Q!%_1$af2!w@1!#dm8<j!#ZR1!vI&!vU'!vS1;!vX%5!w[3k!wR$FQ<K!s/$DQ<E!$,1/!vlQ!%V1+4:!v+IS<l!t8&!%b5,0O2S<mO2Q!+Jd5;S<n!%Uq'!y>0!y26p!%V#%<o!uT$JQ3u!s/$GQ<I!$?I,V!$D5/<p!#EX0qO!%RF+<qO3S<reS<sQ<r!$@V&>!sH+BQ:>O3S<teS<uQ<t!$?s2!$D&$<v!sW-<vO3S<weS<xQ<w!$?s5!+e?$2S<yO1S<z!#aP&3Q<y!s>%{!#i;O!xG5!#wo%!#wL$!#x3+Z!$gp1<|!$gpe!#gF9g!#p004:!|\S}!uP,9>Q1\Q7hf3O2Q7h!|UC~!%HA$LQ1kO2fL!wr,L!wr$=0f9p+04D!|J0!$zd`!yS%!y7%!xd%<zQ!x5Y!s%+:!$Zu~!$ZuX!x[;\Q9j!#:zWH!#:z+=1!#kig!#k`8!$iI%!$w&&!'cB%af4!tQ$!#k3^!#7Y1LO1O2fMfL!#4t%L!#7]'LO1Q=0f9f:fCp+04F!$,,S!$Zo=!#ak3!#R6-g031iS=2!#ai%CQ!&/PV<p!#u@$1~!#Tj,!#aq-@!#aq1!s6,:DQ!%p&H@!#an'@!#an'@!#an'@O!%p&'=3Q6kO2S=4!#I3$=4Q<!'h^'!#T}'=2Q=3Q6mO2S=!$`0$Q=5!sO>nO2S=6!sO&6!sO>pO2S=!'%6%=7!#C$$!sO8qO2S=8!sO&8!sO>tO2S=9!sO&9!sO=74O2S=!$GD%=:!|O%2!#aq3S=;eQ=;eg032mS=<Q=3Q!#ah$4wQ1~O2S==Q52!'-=%6kQ<5O4S=>Q2TQ!s@0m!s@&?!s@4n!s@&@!s@4pQ<>O4S=A!s@4q!s@&B!s@4t!s@&C!s@37!}X$4S=!yZ$==O1S=E!#aI1=FO2S=GeS=HQ=GQ;!$4n$!vW'!yt+!-9w'!s0$!yt%B!yt+BO1Q2lf0O6S=I!v~&IQ1JQ<0O1S=J!vu%K!~S$!w`%!t2Z!,@r&O6S=!%iQ%=L!t7$1O1S=!#M%$=!#3d$2S=O!t:_p!t5%!%4p%=PQ!t,'Q!t,'R!t,^4n!t,%S!t,&S!t,+T!t,'U!#^o$=VO2S=WO2!#i$$46S=X!t5,f0O2Q=KepB0122Q;XQ=OQ=W!sR%5NS=Y!tW,!sR%N!sR/RQ=VQ1~Q=Y!tt,!sM%Q!sM/U!#G%%=Y!u9,!sM%T!sM'!#6C+!v42g036fS=Z!#6@%E!#6@W:IO2S=[!#6C/B!#6C1B!#6C1!s6,<v!#6CI!w~D!#6C'\!{W%3S=]!x0&]Q!{O%!{L9=ZQ=\!{#-3S=^!s_&^!xi&!s_@p!sZ%_!sZ&_!sZF!yy$3S=`!sZ&`!sZ1!#5N+S=aeQ=aeg037kS=b!wp&D!wpYA!#;21A!wm2A!wm2!s6,:=!wmJ!-HV'!s0$!wm%A!wm+A!wm-cQ!#5j12lQ=J!#pJ$!s=0!+QQ%=M!sB6p!s=84n!s=%!#6Q+S=dO2S=eeS=fQ=eQ;Xg0394S=g!$#m%CQ=\Q52g03:<S=hQ2Rg03;BS=iQ!&BG$!#d{-2N!#dv'=jO3S=kQ2YO4S=lO4S=mQ1\Q!t#3Q!sz$Q=iQ!&@i$1ZO3S=n!s^&oO4S=p!xf$Q;X!yA&5^O2S=qQ1!,J+'=j!$8<&=r!#R[%5bQ!&iQ029O!&iQ~!&iQ@!#_N'=j!#_N'!&iYPS=s!#kT,!+iT%!un+!#[&5=t!#kY/!ut2!#5I%!vn$!%U{$=\!&3F$=u!&n<$!,Hx&=u!t5,O2eg03<HS=vQ=\Q=kO2eQ2Rp-0Q55!x8'lO3S=wg03=MS=x!x\/4|!sJ0yO4Q!so&yO2!$rD,101eQ=meQ;XQ!xl$!xj-e!tg+!~%+1Z!tm&!xAc!&qhY{!$eb,!x9G!x6'!&qZ/4tO2!x67!#ge4e!{-p!#fa,!{-O1Z!{-Z!tw&<b!{'+!x,+!us9b!us?!{,873O2S=z!vq&!{,'z!t7,O2e!z7'n!{$7oO3Q!zx;oO3S={!zx,{!zx6pe!#?A%g03>QS=|!sq/!#Hf$!st$O2S=}Q=lQ2TQ=}Q=oQ2VQ=}O1S=~O3O3S>0O4S>1eS>2Q>1g03?ZS>3p,2fxQ1ng03@fS>4Q6_Q2TQ2RQ2Y!s/&4@!s8-VQ2RO1O3S>5O3S>6O3S>7Q2TQ1?Q;zO1Q7tQ;zQ6r!#;L%!s<1u!s<775!$F&$!s<&!#;D&S>8Q;|Q=FQ>0p+04FQ!#<wQK!#<w1C!#<w1C!#<w1!s6-i!$|Y/>9!#=-:S>:Q6K!#=/+!'l^'!s0$!#=/$C!#=/'CO1O4S>;Q6OQ2!+1a%4DQ2:g03B:S><Q6yQ5mO1S>=Q2T!vP$S!+gY%!s4+!/<@'>>!s<&;u!sE,4nO1S>?!s7-oO1S>@!s7-pO1S>A!s7-qO1S>B!s7-rO1S>C!s7'l!s/&7!s|'73!s/'!sJ'7!sd'77!s/';!sv,6Z!u7/6[!s40\!s40]!s40^!s40_!s4+70!s='!up';v!sA':!sA'z!sA36r!ss-g!t%0h!s40i!s40jO1Q2V!zX%3!s$CS>D!s3/E!sJ9FQ2Vg03CCS>GO1Q2kQ74O1S>!{5$==Q!#SR'!#SA'!#S0'!#Rw'!#Rf'!#RU'=DQ!#Cr4!#B/$<4!yH%I!#D#<!sB8p!s=84n!s=9o!s=9!sk:q!s=9r!s=9s!s=86T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=%=!|q8!s$]S>J!t9$hQ=k!s/'nQ2VQ=h!~^%S>KQ2V!#<d%=hO2O1S>L!sH'Q!#^g%!s%$;z!#^m$>MQ4wO2S>NQ;zO2S>OQ52Q!s4$!s/$MQ4wQ52!sV%!#L$$O4!%vW%5!uq%!sYA6lQ5_!sY'6u!sYK]!sY+rO4Q2VQ>O!uZ'PO3S>QO9S>RQ;VQ4?Q4~g03DIS>SQ3w!$PH$2S>T!t%$!s9+Q!sU$O4S>UO2Q1GQ>Tg03ERS>VQ1nQ!#?D$4@Q>7Q>8g03FSS>WQ2!#=~&!#u@$>:O2Q>0O5S>XQ!$Q\&8Q>UO3dQ4Ag03G_S>YQ16!$xy$6f1O!'cN'6f2O1!%~_$!#vQ$Q56!%V[$!s/%1O2O3S>Z!#DM$!sI,!$4|$!s/$0O2!sc&6f3O1!sA$!&#E%S>[Q>!&sz$6f4O1!t$$!sB&g03H=!'wa%3f0n20!#CP&12!s-%0i2Y2b!%&b$Yi2Z2b!${9$Zi2[1n!s1$[S>\Q!uR4>[pB112Y!s+$Z!s+$[S>]f0Q1<Q29Q1OQ28O1S>^!#zd&8!wE%!uR$!sK%!uT$Q1<Q>^O2O3d!&^E%XS>_f4f3!u/&L!&z:-g03HaS>`!#X]%G!#X]XU!#Bd1DO!#Bd0!s6-`!s62i!%>>/>a!#XlID!#Bc'D!#Bc'D!#Bc'D!#Xl+>bg03IfS>cQ>RO1S>d!yN%\Q2QQ1GQ2RQ!0G~$3JjS>eg03L2Q;|g03M:O2S>fQ>dO2O2Q2YO3S>g!$Mw%!&z''If!|3$hO3S>i!#KW,0!v{%N=S>j!#ID%EQ>bQ>RO4!&~O4!-zc%4!-zE$S>k!&~R,!$O/$!u>$OAS>l!u>&mO2O1g03PCS>nQ>b!se$g03QJS>o!sJ&pO3!&~m%O!&{X/!'$+/!xk+H!xkYR!xk2E!xk2E!xk2!s6,:O!x\JE!x\+E!x\+E!x\+E!x\-qQ!xO0!wv5!+33%S>r!ws2Q!wn+FQ>q!wn:!+6s%4!+6U$S>s!wn5qQ!wa%Q>nQ>q!sv&!wO9!'+S@I!t:&G!t:&!'9@-5n!s@,O3S>uQ1!'+:FF!#N8$S>v!sF-!'+:&GfF!'+:P!st%2S>w!t,-2!'+78GO!'+7;!tc&!sC-!'+7,!sC'!'+77K!'+7=>x!s1,y!{`,f0!{\3J!{\Y~!{\2G!{\2G!{\2!s6,:]!{\JG!{\+G!{\+G!{\+G!{\-z!{\CL!#4T${O3S>|!{_<HQ>z!{_:!,pP%4!,p2$S>}!{_5z!{_/z!sv&!{_3!wA0KQ!'/y_!%N1%!wM0H!wM2H!wM2H!#9p4!sm$S>~!w\JH!w\+H!w\+H!w\+H!w\,?0Q>df1!w\51H!#@3$S?1!we&M!s5%2O3S?3!we<IQ?0!we:!/,U%4!/,7$S?4!we+1!we&?0!we-?0!sS%!we2!#4>@M!t2&K!t2&5!#4>3K!#4>&?6!#4>HJ!#4>%?7!#4>5KfJ!#4>P!st%2S?8!t,-!#4>9K!#4><J!#4>>J!#4>>O!x5%9!#4A9?:!s1,;!#4A/!{x+M!{xR?8!{d0J!{d2J!{d2J!{d5!uG$!{aJ!/,7'!s0$!{a%J!{a+J!{a-<Q>df3!{a86!vC%!$pD&!,v%%S?>!{^<L!v;&N!#35`!%wf$??!#381K!vR2K!vR2!s6,9o!vFJK!vF+K!vF+K!vF+K!vF-@!~-:!,|9%4!,{s$S?A!|z+4!~-'@!~-/@!sS%!~-3!wD57!wD%B!wD&!/-p%S?C!wD<M!wD&O!wDaL!#7S5L!wA2L!wA2!s6,=0!wAJL!wA+L!wA+L!wA+L!wA-D!wA:!/4}%4!/4_$S?E!wA+5!wA'D!wA/D!sS%!wA0!#6G@Q!t0&!0OB$S?F!#6G3!0O\&S?G!#6GH!0N0%S?H!#6G5OfN!#6GPN!#6G&I!t,-!#6G9O!#6G<N!#6G>N!#6G>S!zd%J!#6G:K!s1,L!#6G/!{T29!sn%MQ?JO3S?N!{K<P!{K&R!{KaO!#3i$O!{N2O!{N2O!{N2O!#7=4O!#7=MO!{Z+O!{Z+O!{Z+O!{Z-P!{Z:!-,&%4!-+d$S?Q!zP+8!{Z'P!{Z/P!sS%!{Z1!vn/Q!vn&S!vnaP!#3;5P!vk2P!vk2P!vk5P!vkNP!vk+P!vk+P!vk+P!vk-R!vk:!/9l%4!/9N$S?S!vk+9!vk'R!vk/R!sS%!vk-!#3E@U!t-&!0T<$S?T!#3E3!0TV&S?U!#3EH!0S&%S?V!#3E5SfR!#3EPR!#3E&W!t,-!#3E9S!#3E<R!#3E>R!#3E>!0U/=S?X!s1,Y!#Bc0!z{'S!z{&U!#BkRW!zg0R!zg2R!zg2R!zg5R!zgN!/:j'!s0$!zg%R!zg+R!zg-Z!zg:!-4R%4!-44$S?[!y_+<Q!%1y-V!}{X;8O2S?\!v10S!v12S!v12!s6,;4!u}JS!u}+S!u}+S!u}+S!u}-]!}'/]!uo%!}'0!v>3!/>5%4!/=o$S?^!v>+=Q1O!#}[$?_!sH,O3S?`f!&6O$2!su&!s[3!vs+W!#5p`T!#9`$aO2S?b!w&0T!w&2T!w&2T!z55T!z5NT!w6+T!w6+T!w6+T!w6-cQ>=!w6+c!vE&VQ>G!#3q$d!w><X!w>&V!w>&e!va+>Q!w6%!s@%!~@'ef0O1S?fQ?`Q>\Q!#jS&5nQ?_!+X7&m!#jK15n!#jK'?_!#jK0?!#?#'I!sP$mQ!1AR%<!sm$dO3Q?_O3S?hQ7LQ1=Q?_Q1=!u=5Z!u=&X!u=&i!u=+@f0!s?,O!&rM$VS?jf1Q5!$La$?k!sv5!+N5%4!+Mo$S?l!sv+?!#8F%!+N1&S?mg03RMS?n!#9>=[!sv&Y!sv&o!#9>3Y!sv+p!#9>HX!zT%qO3S?r!#9A5YfXO2S?sO1S?t!#9GL!s}&uO2!t6-2O2O1S?v!#9J4Y!#9J<!sp&w!#9M:!sF&x!#9P:]!#9P>y!s1,z!#9P&f@Q;X!~j'!xp-!w$&!xq'S?{!w$&@O!+Yf/f@!%E>$?|!%E>$?}!sD3>O2S?~!wJ,W!#=b%@0!sP3AO2S@1!wQ&XfW!#=$$S@2!sO3DO2S@3!wX?!t3%2S@4!tD-!wX%@5O3S@6!sz3HO2S@7Q1OfX!tD%8!sH3LO2S@9!wr,!t2$S@:O3S@;!sS3OO2S@<!x#,!sS&=O3S@>!x&1\!x&&\!x&5S@?O2S@@O2S@!v<$BO2S@CO2S@!uz$EO2S@FO2S@Gf0Q;X!wg'@Fg03RgS@!t#$Zf@Q2Xp+04Uf8Q4AO6S@IQ;XQ?}Q@E!#3'%!tR%Z!x<$!s6$GQ1=f0!xD$!~_&@Jp+04TQ?|f8Q2<Q4?!#tL$Q2<Q2!#@E&6S@KQ;XQ@0Q@D!t&3>!t&1?q!t&'p+04RQ?~f8Q2>!t#->!t#0L!t#$2Q@Cg03TES@MQ1=Q@1!#:W/Z!#:WQ@4!#:=/W!#:=1W!#:=1W!#:=4!xJ&N!#:@IW!#:@'W!#:@'W!#:@'W!#:@+@Og03TcS@PQ>F!|,$O2O1!{],32Q@N!%r4+!s~$!zX+2S@Q!{X'Rf<Q2AO1S@SQ4?!vR$RO2O6!z@&@1Q@RO3!ws'!t,-!uY+X!#<p$y!#45+!#4_,2S@TO2S@UO2S@VO1S@W!yX0!~-$ZfYO2S@!|k$!xb%g03UgS@Y!vj$!tF%OQ@VQ?s!$yY&=!{r%Q1!|\$Z!&Dh%@U!sC$GQ1~f0Q@X!sv&3!${D+?u!#7--S@[!#<K&fWQ@[O3S@\eS@]Q@\!&<C2Y!uO+Y!sa%^!sa+ZQ@^O3S@_eS@`Q@_!${N2Z!xt%a!sW/aO3S@beS@cQ@b!${N5[!#4U&dO1S@e!$I-&3Q@d!s>%f!&|eczQ!%e42DQ9<!%e45!$M9'!&-nD!&dMa8dQ7MQ!&zC'!$N,H:lQ7M!&o$&!&9_$!$M}'!$v0Z!vQ3!w~%4!$1/+f4Q8z!s3'Q:}Q32!&`J%!#7M+!$N`0!&x]8dfe!ym&dO!%'e&!s0$!yS'dO1O1f9f:!&,d/!$}%`@V!&Zm%@UQ91Q!{V%!zy%!zN%@eQ!yw+9uQ9wQ9xQ!&Y>^!%kf~!%kf{!%jua!&Y>$!%ju+:z!%jK~!%jK6!%j;'95Q!%j'-!&Y@o!$}|1fO1!t7$ff!%,:$gff!s@,!{G&f!{G/f!{G$;f<f]p+04^p+04`!%j;S!&Z<KO8!#:z&WQ?tO3eQ1HfA!#E9%gf0O6i2\1A!sW$\Q;XQ@6Q@BQ!#?7%3!#?7%@OQ!#<j%D!#<j%@5f<Q2DO1S@h!#<9&5O2S@iO6Q@6!#N/&v!#;F1!#E}:!/bv%!#:L%Y!#\u+!#;h$!t0&?!%5r&!t$$?v!uE,DO2S@jf0O6S@k!uC-8Q@A!uC'7!uC4H!#?/2@Q!#>f$lf<Q2HO1S@m!uS'lO2S@n!#>i+7Q@lO3S@o!#>l2!#>A$pO1S@q!ut1fZ!uH-!#>,2pfYQ!#=p+T!#7++0fZ!#=o'!#4i@!#;bO!'C~-!&:[+9dO4S@r!$d>C!~g?7^Q7M!'JP,!#:tG8bQ7M!'nO+!#37NS@sQ!#:X12Q8jO3S@t!#:O%2y!'z/%@uf3O3!~R;S@vf0!#:@8f:!'ya/!#:/ap!#:/&T!&r>+94Q96!%@L'Z!tK+!+uq$4Sp+04T!'{61!~?0q!#SY'!{|'HO2S@w!{|%x!sY$!{|%;Q@@!{|'9!{|4L!~A':f<Q2LO1S@y!{l':O2S@zO6Q@;!~A'w!~A3!#Dd'!}u4w!}u,wQ?w!tw,LO2S@{!tw%|!tw->Q@?!tw'<!tw4O!tw'=f<Q2OO1S@}!tw'=O2S@~O6Q@>!tw'x!tw3`!tw<x!tw,xQ?x!tw,OO2SA0!tw$A!'y]$\!#Qz$f:f1g03VDSA2f1Q2XQ2XQ4Af0O5O2i2]2Hr!t1$]!s+$0SA3!%6d0O4SA!s,$i2^3Hms!t&$^!s+$Xi2_4__rc!s4$_!sg$^i2`4Hinv!s4$`!%G>$n2111!&4I$12!s/$0!#cj$Xi2a3Hf!tP%a!sSEb2H!&91$b!sRC!s+$1!sL'0!sL-122000i2c1e!u-$ci2d4Hso!#7D$di2e3Hfb!s3$ei2f3Hv!s3%fi2g5Hpin!uy%gi2h4Hsc!w3%hi2i4Hsc!&6n$ii2j2T!x%%j!&JH%f;Q6BO2!+#e,!+<d'!%{u&!%|/'!%|A+!+9k,4@Q7>Q7@Q7DO4SA5!$Qk'3SA6O3SA7O3SA8O3SA9O3SA:Q!+${1A9Q!'xE1A8Q!'V$1A7Q!'LV1A6Q!&oV-!tF,!#8`%!&oK%]Q87Q:!&mY2!&m%%]f0!sB6!'yH&32Q:7!&j%,7!&eH$A;Q!&mEE!&nT&A<!&hQ%!s7&Q1!&QO$:O2Q:!v3$=QA;!&hx/;!&om&!&m>$A>!sp&?!sb&A>O2SA@!tq'B!&gb$AA!s4$?!u#-?!s_&BQ!&l&?<q!sN&CQ5q!s\,D!&kR&?!&kR/?O2QABO3SAEQ5gQ32Q<v!#Rd+BO!%S1,O2SAFO!&kU%AGQ!&p$->9!s[,C!s[+!/5v$2SAH!s[&I!uj'HO2SAJ!uj'S!&T^+Q!uu&K!&nI,>a!t',D!t'+D!t''!&lZ%AM!&I1Y!&h^VZ!&9x+9EO3!'D\<!&fea!&fZ$!+,~+!#St^!'9C$!&ejh!&fl%!'jW'AN!suc46Q:k!su+O!$|iN8b!&fH$AP!%#d,!s+$7^Q:jO3SAQ!&fVl!s+$!&Jx%!s+$TQ!yL;!#Bk$5f!$_i&~f7Q9T!s3+9!#VR%]f:Q:qO!$|~&9T!{u+32f6Q:sO2!&er{!|Y$!&eV0:!#^s&!s3$t!&eTt!vT$!&eN-ALO2SAR!%_C/!s%+!%Z',!&dogAQ!{gJ93!zCI!z5/AQQ:{!#]#u;3Q1aQ@u!#7b'32Q8z!-uG$ASQ;:O2!#\vN!xf&!&cL2!xf&!s3$~!&cY>!&PEQ!xU&<qO2SATQADQAEQ!#98'AIQ!#8Y-:5O2Q!#8N%!#7z[!&cKL!+/u:!%a$%2Q;0!&xZ?8^!'aQ:!s229dO!&Z<E!#6Ga!{I%!#7>,U!suC!#6i,!&c,fSAV!w'61!#dr&jO3!x{&@uO2SAWQ1]f6!#d|$4O2O2Q5|!&c@`SAX!#]9$32Q;9!&Zg$AY!s4$6!&bG&R!&Y}3f=fBfF!&b?~!&b?%AR!&b?qAVQ!uh'AYQ;7!uU~!uUE!&\=w;AQ;GO6Q;;Q;@O6Q;HQ!&KM$]Q;LQ;K!&K74A5O4eQ!&K#0Q!&Jz9A:O3O4SAZeQAZQ!&Ju$!&Je'A5Q;UO3SA[!&Ix5A[O4SA\eQA\Q!&;I$!%Y+$!%Ie$>2Q>1Q!%9I+Q!%9D@4@Q!%9D+A]O3SA^O3SA_Q!%8G3!%6d$!%675Q!%62%oO1SA`Q>F!$44&Q>HQ>JQ>KQ!$}s,>QO9SAaQA[Q4?Q!${C3!s@$O4SAb!#Ub$>TQ!${>1!tj%!$zu/Ab!$zu$Q!$w-<Q>`Q>bQ>cQAaO1SAc!$tT7Q>eQ>fQAcO!$t@'AdQ!$s~3Q!$sy0Aa!$><'!$s_7Q>l!tD&e!$7V&!$sU%Q>o!s@&fO!$sPH>qQ!u20AdQ!$pxB!tm/!$p^7!te-!$p^%!t]:!$G^5!$pD0pp!$pD-AgQ!$m1:>z!u=5!$jVA!u=/!$j<7!u=-!$j<%!u=4!tL&?0QAc!$g`,AdQ!$g=B!tL-!$f{8!tL,!$f{&!tL2!v[6!$fa0!v[$!$fa'AhQ!$cK4?<QAc!$a-,AdQ!$`f??@!u/0!$]|7!u/-!$]|%!u/3!t:,!$]\>?D!t:0!$Zu7!t:-!$Zu%!t:0!vA7F!vA4!$Z['AiQ!$WE4AdQ!$W-??P!tu0!$T87!tu-!$T8%!tu1!$T80?R!sx0!$QE7!sx-!$QE%!sx-!um7T!um4!$Q''AjQ!$Mp<?Z!t[0!$K94?]!t[/!$Hu%!t[0!s`%!$H[2oO1SAkp!$H[-Al!$H[D?cQA`!t=$!$Eg2!$EM/!t$%!$EM6AmQAl!$EM/pQAk!$EM&oO!$EM1p!$EM'Ak!$EM0A!':$$!$EM'o!$EM,o!$EM$AkO3SA!#sa&AkQ!$Da$!%kK$Ap!u/'!$DG/!wb$!$DG'AqQ!$DB4!$D$0!sW$!$D$'ArQ!$@[F!s[$!$@['AsQ@Gf0Q!#i1$!uV$!#i&%!s+$!#hz%!s+$`!#gqGa!sLH!#hec!tl$!#jn$d!s+$!#hr$!/Wn$g!s+$!/V5$i!sp$j!#C3L!|P5!,7I56:!,6uV!,6[5!$Xi$!,4D6ei2k2T!s5%k!#Q:&67!,43$q!,9p%!#cF%!s3&1]f8!,G^'!s:%!,4=$!,5,%At!#cy+5Q!,44+!,A>$!un-!,378!,2u15RO3SAuQ!,0V<5Qf;!#l8R6wQ2YQ6xQ78Q7<O4SAv!#lI/6xQ7:!#lI%w!#lI-xO3SAyO3SAzO3SA{O3SA|!#lI3{!#lI3z!#k,%86Q!+e1-89!+7en!#eT'9E!'O%2A}!#Tm8!s+49d!+]B/!s2-SA~!s50B0!+]`;B1!#TnB!+\ma8`Q4zQ8e!#Tn&B2!su+!+ZA$!#TJL!v],@t!+3e$5QO2SB3Q1]Q8z!+Y86!#Sc1f0fJ!#[p%!+Xo2!&7Xn8qQ8}O6Q8~Q97O6Q98eQ99eQ9:eSB4!#s>0y!#s>/AvQAx!z3&32Q9C!#p<+9C!#m+$B5!#p<8!v9$]!'bP-7p!'b>;6J!t#,6J!#_j%!s|=!tZ$!'^t,9!']f%B6!#sqF!u0&!#3o%!s4'!#Y'$9CO2QB5O3QB6!#q6/2y!t%$;!'r$&B7!s]/B!0mg&2!sR->!sR&Q!'a@&:=!#ss,=!u%&8Q!'`wB!su&E!tI+9!u6&q!sl,:!#t'&=!#t'/=O2QB8O3SB;Q5gQ<v!sU&<!uR,>!st%SB=!s[&>9O2SB>!uE4P!tN+?!#sT+O!#sT$B@!t~'>a!su&A!#s3t!+_15!',S4SB!$@iN!#r-@K!#rzr!#an+BC!suaPQ!++S/BD!#r-N9]!#r-$BE!#jw+7^!#qx4!$Hzn3!#q[,5Q@uO3Q5}!y{38o!y{+F!y{'f5!#qR>!$ID@RfQQ:u!#q;6f9f:fH!+B{l!uq$!#q%->aO2SBG!&U72!#p~0!$:gb_Q!,%[/!yhC!$G[9!+2>85O6SBHQ8vO7SBI!yuI!yg2!#q``!&F_1]Q1h!'<e%f4Q81!#6p'9!'^k'f4!'VKL!&FL2GO1O2SBJQ:]!#qs6f2p+04AO6!yG-!#qfcB9O2QB:QB;Q!#79'B=Q!#6{'B?!#qc$!#6]%BA!yd+!v9,!%{}2!+^ba!yi%!+/W+!yiZ]!+FG0BH!xnP!$Mg%SBK!$Mj0!vS$!#33+!,jq$!#ZW%f3!y&$f5!xj@!$M:%SBL!#o&'!+Oz,!#wR,!y'-!#=]'5O2SBMQ32!y:$^!s@$BJ!yD86!yD@Q!~v'QBKQ!tY'!t$+!{%%!t$Y!#m6S11!#Q%D9zQ;<Q6J!'DugQ!#=e:9Z!+O<-!'se37Y!$^H>!&[L9!s+$A~!#K5/!'fq0BN!$XLd!#<k,!#>YY!#KY0O!}+ZBH!#@^C!'Cq-SBP!}Y-!,;,$!#7Mc9>Q1]Q!,#X$3O2f2O2SBQQ5sQ1\f6!&W-$1kO2SBR!#b=$8mQBR!$0GS!#7d'fIO2fJfI!'Bo$@fD!|,%!#=nkO2O6Q9{Q;<Q9C!{g~1~Q8[!+L}6!{I+!#Ryf!#RL,!sH;!#>$,!&^@9!+V6G!'Jo3!yl`@tQB3Q1\f5Q1]!+HL%!$yb$]Q1^QBFO2Q1aQBF!'J7>!y^;;F!#T4<p+04C!$fhl!$r%$]Q9}Q9|!#|E5vO4eSBS!#T/,w!$H58aQ5Q!+8<,SBT!$H80aQ5Q!#RT+SBUQA<Q!$Fy-A?QA@!sn&AA!$2&$C!#h:%:B!#h:&f@Q:BO3SBVeSBWQB!$Q6$~Q!$E=$!sH$CQAFO3SBXeSBYQB!+-{&>9!sH->9O3SBZeSB[QBZ!$pl5!1g3$2SB\O1SB]!xE&33QB\!s>%^!#PDV!&m<4!'oe+B0!#8W2!+alC!#Nqa8eQ4zQ9M!#B82!s[FAP!#GlWSB`Q!|Q/!y+%3!|:%5QQAS!#GPBSBaf0fL!$-i%MO!'],,M!$gM%@O5SBb!|/k!#@%+QAT!#MR2!#FiU!'b4;!&qh0!wIE!$FG':!&FqQ!&rC&Bc!#5$,\Q<m!#L:$!wO$32Q@u!#L%2!#F71SBdf0Q1aQ:!+b}$!wZ&CO1Q:Kp+04!$a60:!vh,!$1{I!$1s2!'VB':O2SBeQ!'V76Aw!$1~M|O3O4SBfeQBf!$1~3w!s/'vQ;TO3SBgO3SBh!$245BhO4SBieQBiQ!'FW'<7Q<PQ!';p-!'3b-!'/^-!''P-!'##-!&|T7!&uBc!}6,!#],,!#EJ~!#EJ+!#Du,!&z0$!#iRX9>Q!#CF%]Q1^f3!#<KHf0fMfL!&rc$CfG!#Ku/!&yu~!&yuO!#oA,!&~]}4]Q!#H7/!&xK$!#3@Nj!u%,9>!'0;%iO2!'0;%H!#7kA8SBk!#GT'LO2!w]&p!&~Up!&w>6!&qP%Q=GeSBl!$<hR2YQA]O3O3SBm!$<RQ!&KV9!&KI4!&KA'!&K9'!&K1'!&K%'!&Jy5:Q!&GR9Bn!$=hDBoQBh!$=h7!s@$O4SBpO!$=h9!v$%!$=h/Bp!$=hMBoO1SBq!$=h>BqO!$=h'Br!$=hCBo!$=hD!tD%s!$=h5!s@%t!$=hL!u20Br!$=hC!tm/!$=h7!te-!$=h%!t]:!t[1!&-d7!&-J$AuQ!&'x,Bu!uF,SBv!$=p1!uE4!$=pA!uE/!$=p7!uE-!$=p%!uE4Q!$=p'Bq!$=p,Br!$=pC!tL-!$=p8!tL,!$=p&!tL2!vc0!%}18!%|o$AuQ!%zB,Bw!vc/x!$=x'Bq!$=x,Br!$=xC!u7/!$=x7!u7-!$=x%!u73!t:,!$=xA!t:/!$=x7!t:-!$=x%!t:0!vI1!%q37!%pq$AuQ!%nD,B!$Du,SBz!$>$$Br!$>$C!t}/!$>$7!t}-!$>$%!t}1!$>$3!sx/!$>$7!sx-!$>$%!sx-!uu1!%gc7!%gI$AuQ!%dw,B{O!$>,<!t`/!$>,7!t`-!$>,%!t`/!%Zu$?gQ?hQ?kQ?m!$:_/!%W?8!%Vz$AuQ!%TA,B|O!$:d/!%Sw2!%S_$!%S;-@1!$4<$B}Q@CO2SB~O2SC0O2SC1O2SC2!%Oy/C1Q!%O['C0Q!%Nc'B~Q!%Mn$!sm$Q!%Mi1!%$D$Bn!%KD+5RQ!%Jd'5RO2SC3O6QB}!$>3%5R!%$=-5R!%$1'C!-e^&5R!s=$eQ!%7-$SC!#@x$!%7+BBn!%7+-Q@hQ!%6r&!%5PIBn!%5P+@lQ@mQ@nO6Q@oQ!%,;IBn!%,;-Q@yQ!%,%&!%+'IBn!%+'-Q@}Q!%'q&!%&s'!%&>5C5!$@3~!$@3~!$@3L!%%8$5Q!$;~R!$;m-!$</%!$;m%C6!$;m,C7O3SC8O3SC9O3SC:O3SC;!$;m2C:!$;m2C9Q!$4x1C8!$4x2C7Q!#`%-!tF,!%%855Q!#_b'C<!%%;4!sE/=!#`%9]QAA!sO$!#`%$!#_e$!#_I$!#_,$B]Q!#^VX!#Lf,!#^4~!#oC'6!#oC,C>!#YlH!$qj$!s^+!#^7QC?Q!#^7/]!-^L&1]QAS!wE&!#MJ=ASC@Q!#]lz!x8Y!$p?F!xGr!$nZD!x<-!#}y$!#lVTSCA!#lY2!$n3$!-c6%CBf6!#VpF!#RJ%CC!#}o'2yQ?!%hY&OO1!#}X%!|a%N!s>,Q?Of=f>fB!#lUS!$kBL!#_n^]Q;LQBe!#_c4C6!#_cLC;O3O4SCDeQCD!#_c2C6QBgO3SCE!#_U5CEO4SCFeQCF!#_U%!#TyW>5O3O3SCG!#TyQA`Q!#S[FCHQCE!#S[7!s@$O4SCI!#S[:!tb%!#S[/CI!#S[MCHO1SCJ!#S[>CJO!#S['CK!#S[CCH!#S[D!tD%L!#S[5!s@%M!#S[L!u20CK!#S[C!tm/!#S[7!te-!#S[%!t]:!t[0AgQ!#S4/CN!#S41!tv4!#S4A!tv/!#S47!tv-!#S4%!tv4Q!#S4'CJ!#S4,CK!#S4C!tL-!#S48!tL,!#S4&!tL2!v<1hQ!#Re/CO!#Re'CJ!#Re,CK!#ReC!th/!#Re7!th-!#Re%!th3!t:,!#ReA!t:/!#Re7!t:-!#Re%!t:0!uz1iQ!#R>/CP!#R>$CK!#R>C!tV/!#R>7!tV-!#R>%!tV1!#R>3!sx/!#R>7!sx-!#R>%!sx-!uN1jQ!#Qo?!t9/!#Qo7!t9-!#Qo%!t9/!$g?$AnQAoQApQ!$eP1ArQ!#QH2AsQC2f0Q!#KW~!#KW~!#KWN!$ddmAt!$dd\Au!$dT,SCQ!x|,!'Sx$k!tz_!-}Q@Q4@Q5vO2Q!-}56CR!-}5Z!-|s4CRO1O3Q!-zb6ei2l2T!&yW$l!#P6%Q5Q!tJ%q!/$=&!$fY'4O2QCB!$fy%4!$g,,5O!/%$+Q!-{J$!%4/$5Q!$v37!x40!-s]$!wr+!wK/!$fo'7!#Qo+!#Bk&:!&#u%<!&;N`9O1O1SCSO2SCTQ!&$7-9!&$719!&$719!&$74!ss$Q!&$4H9O!&$4&9!&$4'9!&$4'9!&$4+CUO3SCV!#T^5!-jR+zQ71O4SCWQAxO3SCXO3SCY!-+e+:!-h0/9!$GP'9O1f!#S/&!sB-!-h'0:!-X+>!sH$;O!-X+6!sv+!-X+'!s8-!sn'eQ!-_4,;!tg+!1jb$44p+045!-_4:!-#/:;Q!-#/'!y:%=!y:R65!xx0:!xx2:!xx2:!xx5:!xxN:!xx+:!xx+:!xx+:!xx-Z!'RO$C[!'RO$!-%O>CZ!-^X'!x#$!-%O0:QCU!-^R%C\!|h&CVQ6vQCX!yL0!-^R,!y0$!s0'f=!yL'!sB,!-^R0:!-^RC!yL9!sv+!-^R0!yL1~Q!-Yc,;!tg+!yL2SC]!yOYC[!-YcDCZ!-Yc>!w#%v!w#$^!w#,!}W$!vX&!$Qo'!}E0O2SC_!vd$aQ5U!,P%4!sC-!$j>,!&04'CS!#4l+O2SC`!$=f'8QC`O3SCaeQCaQ!&0e1:!tQ+:!s^%b!s^+;QCbO3SCceQC!01&'!{M'!+OD$Cd!sT/dO3SCeeQCe!$>q5<!$>q%Cf!#9c$!$>n$C!%{5$!$>k`!$t3~!$t3$eQ46Q8`!$>IPhQ4z!$gh+O!$tZ]]!$>F-UQ8zO!$tWDF!xE&E!|2+E!-NH$!$tWm7PQC_!,u,'!s1$!}^&8yQ8|Q!}<5!#<s%C_O2SCg!%tc%C_!%tc1!s_3!,Zs%5U!t@$g!'Xg'!$;:$CUQ6z!-A[$CUQ71!sB%!}G1CW!}G$h!}G,!$Hx3!th&`O2SCiQ!$Ho'32QC`!$rf+C`!$p>$Cj!$rf8SCkQBUQ5q!sP,l!#AU%!s7&!{c$h!t7$QCjO3SCm!,S{%64!#9m+O!%g=%CnQ!,Sl7!}6&o!sX&;!|j%p!s[&q!t3'pO2SCr!$@E+8:!$r_$Cs!,Rh6!}Z$SCt!s{&<!s{%!%Xr$SCv!%$PeB`QBaf0f!+ok&IO!$Ey,I!$Ey,Cw!zdk!|_$!$fD-CuO2SCx!$``&cQ!$C0&;?!$C0-?O1Q!+}\$6!$C0`7PQCi!'la$CyQ;<!xw$!tJ$;=Q!,#>0;O!+I;/;O1QCop+041p+042!,#/3Cz!+s}-CT!#8Q-O2SC{Q;I!#8h3|!$D\'CU!$D\$C}!s4'DO2SC~!|N5!$Dg%M!|K%O2SD0!#d14!sP$!#d1+YO3O4SD1eQD1Q!+se1;QCZO3SD!#s~&!$D~'CWQ;SO3SD3O3SD4!#dO0;QCZQD4O4SD5eQD5Q!+s%1>!+s%$D6!+s%=>!+s%$D7!+s%$D8!sG6KO2SD9!+qv$D:!sG6OO2SD;!#~c$D<!sG6TO2SD=!+s%$D>!sG6XO2SD?!t1&@!sG52<O2SDA!&Ti$DB!sG6DO2SDCQ!&2E'CoO2SD!#w=$DE!sW6>O2SDFQ!&UE'!21V%SDG!+%@$DHO2SDIO2SDJO2SD!u|$LO2SDMO2SDNO2!+rv$D8QDN!+rv$D:QDM!+rv$D<QDL!+rv$D>QDKfD!s1$@QDJfC!s1$BQDIp+048!s4$EQD!tg$7!s4$G!+s%%6!+s%A!xI$!#IU+>!#IUQDD!#IU/;!#IU1;!#IU1!s6,Cd!#III!0ak'!s0$!#II$;!#II';!#II+DO!+r{5D!$&7&DOQ!+rs4D9!sD-!+rc$DP!sG0;!sG,!+rc4D=!sD,!+rc4D?Q!ss2A!ss-3!sU4C!sD-!+rc3!y}%!sD&!+rc?DQeQDQeQ;yQDO!xA%;|O3SDReSDSQDRQ!$P<$1\Q!+ka$!+kE7!#:H$DT!#6H+<!+j'&DUO2SDV!s[1_!s[-WQ!+k='!s[,!}U$!2Fn0!y%%!s[&ZQ!+k='!s[,[O2SD\!s[1i!#<I/D]O2SD^Q1aQD]Q<!}#$_O2SD`!}9&aO2SDbO2SDcO2SDdO2SDe!+#7$!+kA@3O!'vh5Q<SQ!+h}1!sN2O4!v~$:QDe!s/$!+hz+Q<YQ!+e-2!+lN7Q<\Q<]f0Q!+aq,7!t48<QDdQ!+anH_!t89aQ!+^w6_!t<7DVQDc!s/$TQDU!t<2!y=+>!#<_0>!#PU%!tL9fQ!+\;3>O1!scB!t\&YQDb!s/$WQDX!t\3!%$P&>!#Hz'!s~&_!s~-!+`Y7Q<iQ!+YR3!sc&!so'!sm17!sr%5!tr6\QDa!s/$ZQD[!t-'lQ!+Wi,!to0!tc6p!#T,$!sk$`Q!$Z8$D^QD!&Z1&Cu!#P>-uO3SDfeSDgQDf!sH&86!sH+>Q86O3SDheSDiQD!&IL$~!%?=$!sH'7pO3SDjeSDkQDj!#Q,5!,/-$2SDlO1SDm!#Q0+D!/C=$Dn!#F<M<}Q!+T0&H!&Mt$HQ>~!$TJ$!#Mnn!v/%!uk%!uO%DmQ!txPBjQ!$VD,H!tx{!+N\AQ!+NW'?!#f&WCtO!'180<!#=G1<!#=G1!s6,D!'RIJ<!#=G'<!#=G'<!#=G'<!#=G,o!+NW$D!z>$aQDp!+M]9Do!+NW$Dq!sO&q!sO>nO2SD!-84%Dr!sO>pO2SD!0Sw%Ds!+M]9Do!+NW$D!-7B%Dt!sO>tO2SDu!sO&u!sO=74O2SDv!sO&v!+NW;DweQDweQ=<QDoQ=FO2SDxeSDyQDxQ!+L$:!/CzC!+L$&D!-py%Dz!+CO%SD{pB!+Kx?!t&F!+Kx,D|!t/&|!+Ib&D}!t/%SD~!t2_!%_K$E!+ng$QE0!t,'E!0U7$2SE!u9_!+Kp%E!#[e%E3!t,+4!t,'5!#?C$E6O2SE7O2Q1~Q!+Kk'!/EX$2QD{!+Jp,D~QE7!sM$Y!tM,!sM%}!sM-E2QE6Q!+Kf-!sM'E1!sM/5Q!+Kf1!sM+4!+KfCQ=ZQ7q!+IE&E!+Vp%E8!+IEB7q!+IE/E!+W$%E9!+HiB7q!+IE&E!+W3%E:!sZF!+IE%E;!sZ&;!+IE;E<eQE<eQ=bQ6PQ=dO2SE=eSE>QE=Q;X!+De+?Q7qQ=lO4SE?!#<;%=qQ!+C}=5!#>a7=sQ!+AW15O!+9P;7sO!%BF&7r!+AD/Q=v!t^$!+A?,=w!+92+!t{%!+@v%!s1%!+8|3E?!+8|$Q!+8u'!s\$2!+8a$lQ=~O3SE@O4SEAeSEBQEA!$:J4A^!$:1+E@p+04BQ;rQ6KQ;s!$:1/@!$h+~!$h+/!s/&!+4#<6SQ6X!tH+6SQ6YO1Q!+1D-!s$7SEC!$<81!'~z+!'~q&SED!$<K/PO9SEEQD4!$<K7!s@$O4SE!%+>%!&#j5!v|$!'{}4;rO2QE@O5SEG!$<g,EF!$<gG=3Q>cQEEO1SEH!$<g>E!#9R$2YO3SEI!#P\%!'/j'!3t5%SEJ!$3C;AQ=3QEE!$16'!$#T%p+04!3wu%4!3wW$SEK!$9Y3=3Q>l!tu&!$1X'=3!s[%>o!s@&!$=@J=cQ!uc0!uF5!1,]%SE!$5c<B!sm$!uF8!11E%4!11#$SEO!uF5cQ!u>-c!sS%E!$=qE!t:4E!t:&C!t:&P!t:-!'3V$C!$,q=!um&!'7U,BO!'H0'Au!sI-!'730=[!sU-2O!'I=7C!s;2!'6q,!t3-!sC&!'6n,!sC'!'6k7G!'6k<!#7m+!$-,-!'r:3F!#Fo%>:!#EF$>;!#Dt$ER!y'C!2b+%SES!y'<DQER!y':F!$H^,O5SET!y'4ER!y'-ER!sv&!$A~9>bQEH!$A~,!t}+?1Q>hO3SEU!$GA@!tt-!$GA,!$B4&>b!tZ-!$G9&!tZ2QBv!'hv-I!#JhQ>wQ!#J`-F!#J`1F!#J`1!s6-!#ZY&F!$'XM!10V'!s0$!#AJ$F!#C6'F!#Jl+EVQEH!$D5,!vw,=Q>{O3SEW!$GS@!vw/!$GS+!$DC&>z!vw/!$GS%E!$DC7!tH,BQ?!z7$X!$GO@!tH-!$GO,!$DQ'0!tH-!$GO&!tH0QBx!$D5$!tH,MQ?9O3SEY!$G/@!tH/!$G/+!$DC'@!tH/!$G/%E!$DC;MQ?D!sx0!$Fm+!$DC'D!sx/!$Fm%!sx-QBz!$D&-O!za&Q!'TlR!0&40N!za2N!za2N!za5N!zaN!3o8'!s0$!za%N!za+N!za-Z!v=0!$HT+!$FG'P!v=/!$HT%!v=/2!$H<2=!'M\%!3o_&SE[!&072!sS/!t5&R!'O5-!$Hi%!'O5+E\!t=1!#5c,T!#5c%R!#5c%]!t&+!'O5&!s@%O!&0f-QE[!$s;%7!'Mz3!$ID,!'M`%!2dv&!u;$VSE^!'M`'!sY'!#7$+?!'^c1!&/w6^!#<G3!3lKO!'TL%E_!#<JC?b!sX-2O2O1SE`!#<M4U!#<M<!t9&a!#<P:!sF&b!#<S:!3l@ESEc!$LX0!wM5!vD&!2iF1!$wA/!#3k%!'Kp,!2g]%SEdQ1\QB!sL-!'KC1?\!sX-!vD&eO3SEf!sY-7Q1OfT!sw%g!s>-!'Jp,!-6#$EhO3SEi!sI-!'Jf,!sI&jO3SEkQ!'Jf7!2iG5SElO2SEmO2SEnO2SEoO2SEpO2SEqO2SErO2SEsO2SEt!$yk/EsQ!'Ja$Vf!&L`$!5_{1W!#KG$up+04Q!'Jz%Q!$zB$Er!|$&!tc%V!'Jw$!'Ja$P!'Ja7E!#R[&!si$EdQEq!si3!'J^1E_O!'J^,N!'J^7!s|1B}QEp!${k2?]Q@PQEC!${k2!${`&!${$-EfQEo!${$2!sg,!${$&EeQ!'3#'Ee!tL$Ef!uD&E`Q1!'2|G!38c$!#mO&UO!'2|8E!$<r&!t$$E`O3eQ!'2r$!u+-gQEn!$|E2!u+,!'2o3;5!{'%vQ!'2h'Ev!'JP-7QEv!'JP4!$>-'T!#mf'TO1O2SEwO2SExO1SEy!us1fVO!'2{;ExfU!'2{+Ew!sC$GQ1~f0fVO!'Il4a!#4Z-SEz!v6&~fSQEzO3SE{eQE{!$@&2U!tz+!w$$SE|!s^+VQE|O3SE}eQE}!$@&2V!}@%~!sT/~O3SF0eQF0!#m{5!'W:&F1O!$@&,F!xR%!#k{L@sQ@vf0f!#z,&`!#p|'`!'1fqEx!$<%%Ew!'1f:V!tK+!1/|$4Op+04P!'1f=Ey!#9#'eQ!'1\$!zf-iQEm!%'D2!zf,L!|l'hQ!'1R'Eh!|l%i!|l'a!|l3!xJ+!|H4a!|H,aQEa!t`${!t`2kQEl!%+=2!t`,!%+=&EjQ!'1;'Ej!t`%k!t`'b!t`3`!t`<b!t`,bQEbO3eQ!'1-$!t`&!'1''QA2f1QEu!'0~-!sq$!'0x%!$/C2SF2O!%,]~!%,]~!%,]O7!%,]-!$W}7CWQC7O3SF3O3SF4Q!$QX1F3Q!$Mi1C7Q!$CZ-!%+Q3CiQ!%+='CkQC=QClQCmQ!$B4'CqQCrQ1]QCs!%+&&!$@vgC?QC@Q!$@SwCx!/>9pQCAQ!$}\1!'0/&KO!$}\0J!s>,Q??!$}\~!$}\RCyQCzO6QC{Q!$@n$]QC~QC}!$J$56O4eQ!$@MDF4O3O4SF5eQF5!$@M%!$@='C6QD!zb$6!$@/5F6O4SF7eQF7Q!$4q$!#vA$!#m7$!#j49>6!#j4QA`Q!#h,3!#gr5F8QF6!#gr7!s@$O4SF9!#gr:!tb%!#gV/F9!#gVMF8O1SF:!#gV>F:O!#gV'F;Q!#g?BF8!#R-'!#f};!tD%<O!#f}4!s@%=!#f}L!u20F;Q!#ffB!tm/!#fL7!te-!#fL%!t]:!#fL5!#f20pp!#f2-!#cR:ER!u:5!#buA!u:/!#b[7!u:,!#b[&!u:4Q!#b['F:!#b[,F;Q!#bMB!tL-!#bM8!tL,!#bM&!tL2QCN!#bM$EVQF:!#`0,F;Q!#_zB!tL/!#_z7!tL-!#_z%!tL3!t:,!#_lA!t:-!#_l8!t:,!#_l&!t:0QCO!#_l$F;Q!#_^B!t:/!#_^7!t:-!#_^%!t:1!#_^3!sx/!#_^7!sx-!#_^%!sx-QCP!#_^0EZ!sx0!#]A7!sx-!#]A%!sx/!#\l5!&eP$!#]A'F>!#]AG!&fR%!#]+2!#\j/!t$%!#\j6F>!$~6%7!&e?&!#\@$p!#\@;!&ix/!#\@C!sT$!#\@'!#YTF!sX$!#YT'Etf0Q!#EG~!#EG~!#EGN!$}Qy2Y!$}Q<F?!$}QlF!0n=$!$}Q7!s/$l!u[Li2m2!04/%mi2n2!04Z%ni2o1!04V$o!#U{+5f!#Ci$!109';I!s:36!#y`@!3z8%4!3z883!3z8$4!3z8O3!3z8>3!3z8D3!3z8@3!3z8>3!3z8>3!3z8>4!3z8Oei2p2C!&:e$pi2q5C152!we%qi2r4C17!/{[$ri2s4C15!s4%si2t2H!x^%!1y`$<i2u3P!$mj%ui2v3P2!/pS$v!}>B<i2w3P2!0>w$w!sSEx3P2!#S'$x!sSEy2P!ub%y!~F7!sR1z2P!&J0$z!sR?!ub%{2U!{N%{i2|3UPV!s3$|i2}3UH!#KO$}i2~2UO!s2$~i303MZmpB2130i311T!s1$1i323MH!s>%2!s9'33MP!s9%3!s9'43MW!s9%4!s9'53_H9pB0135i363HGR!s3$6i373_H!u@$37!ulD383_H7!sS$8!sSE93_H!xQ$39!sSE:3_H!xq$3:!sSC!sF+0!ss;;3_H!y9$3;!sSE<3_H!y9$3!t$F=3_!/1y$3=!sSE>3_!/&q$3>!uwE?3_H!s3$3?!sSE@2_H!sR$@!z<D3A3Hf!}[$3Ai3B4RODP!s4$Bi3C4RODS!s4$C!s:%!s2%i3D3HIN!t0$Di3E4HOUT!s4$E!ulEF5Hstrm!sU$F!uAEG3HPB!sS$G!sSEH3HHD!sS$H!sSEI3HPV!sS$I!sSEJ2HW!sR$J!sREK2HS!sR$K!sREL3Hsp!sS$L!sS=i3M2RF!wB$Mi3N2Ch!s2$Ni3O2Cp!s2$Oi3P2!#ZJ$3Pi3Q3Hol!s}$Qi3R4Hao!yR%R!wfES4Eout!sT$S!sTET3Ein!sS$T!ucEU2Lh!sR$U!sREV2L!v6%V!sREW2Lw!sR$W!{UEX4HGO!#6/$Xi3Y3HR!s3%Yi3Z2HC!sm$Z!s+$<i3[2MF!s2$[!tSC!sL$=!sLH!~KF\3HR!tY%\!sSC!wiC!sl$?!sLH@!x]E]2Zs!sR$]!sxHN!v/HO!sLHP!xJC!v{%i3^2MP!s2$^!w/E_2M!}a%_!tRH!#6yE`3Hpb!sS$`!syH@!syEa3Har!sS$a!sSEb3Hsc!sS$!#Kz?!{s%c4El!0s=$3ci3d3Eh!s3%d!xxEe3Ew!sS%e!sS=i3f3HS!#<+$fi3g3HR!|j%g!t/Eh2H!#8F$h!u>+0!u>;i3Hhv!sS$ii3j3Hao!s3$ji3k3Hai!s3$ki3l3Hs!u&%li3m3H!uq&mi3n3P1!#=N$ni3o3P1!#=-$oi3p3P1!tb$3pi3q3HRG!s3$qi3r3HDI!s3$ri3s1X!s1$si3t1!#:{$ti3u2m!so%ui3v4reg!t?%vo").
Qed.

(* ------------------------------------------------------------------ *)
(* +0x154 (s1 := a1 = have', len = have') / +0x184 (len in s1): len <u left ? +0x188 (all := 0) : +0x15c (all) *)
(* ------------------------------------------------------------------ *)

Definition b2c_pc (len l : Z) : word :=
  if len <? l then ((waddr! (AddrP.f_deflate_stored + 0x188)) : word) else ((waddr! (AddrP.f_deflate_stored + 0x15c)) : word).

Lemma b2c_154 : forall regs m1 m X len l,
  DI m1 m X -> HREGS regs -> getr regs 11 = zw len -> getr regs 21 = zw l -> 0 <= len < 2 ^ 31 -> 0 <= l < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x154)) : word) m s6p_rom) (mkst R (b2c_pc len l) m s6p_rom)
    /\ HREGS R /\ getr R 9 = zw len /\ (forall r : reg, reg_in r [9]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X len l HDI HRG P11 P21 Hl Hl'. open_di HDI. open_hregs HRG.
  unfold b2c_pc. destruct (Z.ltb_spec len l) as [T|T].
  - run 4%nat [true] (@nil (option expr)) [(11, EVar 34%nat); (21, EVar 35%nat)] [(34%nat, 2 ^ 31); (35%nat, 2 ^ 31)] [len; l] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  - run 4%nat [false] (@nil (option expr)) [(11, EVar 34%nat); (21, EVar 35%nat)] [(34%nat, 2 ^ 31); (35%nat, 2 ^ 31)] [len; l] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

Lemma b2c_184 : forall regs m1 m X len l,
  DI m1 m X -> HREGS regs -> getr regs 9 = zw len -> getr regs 21 = zw l -> 0 <= len < 2 ^ 31 -> 0 <= l < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x184)) : word) m s6p_rom) (mkst R (b2c_pc len l) m s6p_rom)
    /\ HREGS R /\ getr R 9 = zw len /\ (forall r : reg, reg_in r []%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X len l HDI HRG P9 P21 Hl Hl'. open_di HDI. open_hregs HRG.
  unfold b2c_pc. destruct (Z.ltb_spec len l) as [T|T].
  - run 4%nat [false] (@nil (option expr)) [(9, EVar 34%nat); (21, EVar 35%nat)] [(34%nat, 2 ^ 31); (35%nat, 2 ^ 31)] [len; l] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  - run 4%nat [true] (@nil (option expr)) [(9, EVar 34%nat); (21, EVar 35%nat)] [(34%nat, 2 ^ 31); (35%nat, 2 ^ 31)] [len; l] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x15c: all = (len - left == avail_in) (subw, lw, xor, seqz) in a1 / +0x188: all = 0 in a1; then a2 = min_block
   (SP+40): len >=u min_block ? +0x1b0 (the block) : +0x194 (the break test) *)
(* ------------------------------------------------------------------ *)

(* zlib 1.4's all (       's D6U b2_all) *)
Definition b2_all (len l ai : Z) : bool := (l <=? len) && (len - l =? ai).

(* the 64-bit compare of len (>= 0) with a sign-extended 32-bit value *)
Lemma sx_mod_ne : forall len sx, 0 <= len < 2 ^ 31 -> - 2 ^ 31 <= sx < 2 ^ 31 -> len <> sx -> len <> sx mod 2 ^ 64.
Proof using HMB.
  intros len sx Hl Hs E. destruct (Z.leb_spec 0 sx) as [P|P].
  - rewrite Z.mod_small by lia. exact E.
  - rewrite <- (Z.mod_unique sx (2 ^ 64) (-1) (sx + 2 ^ 64)) by lia. lia.
Qed.

(* seqz (xor (subw d) (lw a)): the 32-bit values agree iff d = a (       's D6U all_bit) *)
Lemma all_bit : forall d a, 0 <= d < 2 ^ 31 -> 0 <= a < 2 ^ 32 ->
  (if Z.lxor (szwrap 32 d) (szwrap 32 a) mod 2 ^ 64 <? 1 then 1 else 0) = (if d =? a then 1 else 0).
Proof using HMB.
  intros d a Hd Ha. rewrite (szwrap_small 32 d) by lia.
  assert (Hsx : - 2 ^ 31 <= szwrap 32 a < 2 ^ 31).
  { unfold szwrap. change (2 ^ (32 - 1)) with (2 ^ 31). pose proof (Z.mod_pos_bound (a + 2 ^ 31) (2 ^ 32) ltac:(lia)). lia. }
  assert (Eda : (d =? a) = (d =? szwrap 32 a)).
  { destruct (Z.ltb_spec a (2 ^ 31)) as [L|L].
    - rewrite (szwrap_small 32 a) by lia. reflexivity.
    - assert (Neg : szwrap 32 a < 0).
      { unfold szwrap. change (2 ^ (32 - 1)) with (2 ^ 31).
        rewrite <- (Z.mod_add (a + 2 ^ 31) (-1) (2 ^ 32)) by lia. rewrite Z.mod_small by lia. lia. }
      destruct (Z.eqb_spec d a); destruct (Z.eqb_spec d (szwrap 32 a)); lia. }
  rewrite Eda. set (sx := szwrap 32 a) in *.
  rewrite (lxor_mod_pow2 d sx) by lia. rewrite (Z.mod_small d (2 ^ 64)) by lia.
  pose proof (Z.mod_pos_bound sx (2 ^ 64) ltac:(lia)) as Hsm.
  assert (Hnn : 0 <= Z.lxor d (sx mod 2 ^ 64)) by (apply Z.lxor_nonneg; split; intros; lia).
  destruct (Z.ltb_spec (Z.lxor d (sx mod 2 ^ 64)) 1) as [T|T].
  - assert (E0 : Z.lxor d (sx mod 2 ^ 64) = 0) by lia. apply (proj1 (Z.lxor_eq_0_iff _ _)) in E0.
    destruct (Z.eqb_spec d sx) as [E|E]; [reflexivity | exfalso; exact (sx_mod_ne d sx Hd Hsx E E0)].
  - destruct (Z.eqb_spec d sx) as [E|E]; [| reflexivity].
    exfalso. rewrite <- E in T. rewrite (Z.mod_small d (2 ^ 64)) in T by lia. rewrite Z.lxor_nilpotent in T. lia.
Qed.

Definition b2b_pc (len : Z) : word :=
  if len <? MINB then ((waddr! (AddrP.f_deflate_stored + 0x194)) : word) else ((waddr! (AddrP.f_deflate_stored + 0x1b0)) : word).

Lemma b2b_15c : forall regs m1 m X ln len l,
  DI m1 m X -> FRM ln m1 -> HREGS regs -> getr regs 10 = zw strm -> getr regs 9 = zw len -> getr regs 21 = zw l ->
  0 <= l <= len -> len < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x15c)) : word) m s6p_rom) (mkst R (b2b_pc len) m s6p_rom)
    /\ HREGS R /\ getr R 9 = zw len
    /\ getr R 11 = zw (if b2_all len l (cs_avail_in (ds_strm X)) then 1 else 0)
    /\ (forall r : reg, reg_in r [11; 12]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X ln len l HDI HFR HRG P10 P9 P21 Hl Hlen Hai. open_frm HDI HFR. open_di HDI. open_hregs HRG.
  pose proof (zsl_avail_in DPImg.psegs _ _ _ _ _ Zs) as C8.
  unfold b2b_pc, b2_all. rewrite (proj2 (Z.leb_le l len) (proj2 Hl)). cbn [andb].
  rewrite <- (all_bit (len - l) (cs_avail_in (ds_strm X))) by lia.
  destruct (Z.ltb_spec len MINB) as [T|T].
  - run 8%nat [false] [RVal (EVar 37); RVal (EVar 38)] [(10, EVar 34%nat); (9, EVar 35%nat); (21, EVar 36%nat)]
      [(34%nat, 2 ^ 63); (35%nat, 2 ^ 31); (36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 32769)]
      [p_strm p; len; l; cs_avail_in (ds_strm X); MINB] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  - run 8%nat [true] [RVal (EVar 37); RVal (EVar 38)] [(10, EVar 34%nat); (9, EVar 35%nat); (21, EVar 36%nat)]
      [(34%nat, 2 ^ 63); (35%nat, 2 ^ 31); (36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 32769)]
      [p_strm p; len; l; cs_avail_in (ds_strm X); MINB] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

Lemma b2b_188 : forall regs m1 m X ln len l,
  DI m1 m X -> FRM ln m1 -> HREGS regs -> getr regs 9 = zw len -> 0 <= len < l -> l < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x188)) : word) m s6p_rom) (mkst R (b2b_pc len) m s6p_rom)
    /\ HREGS R /\ getr R 9 = zw len
    /\ getr R 11 = zw (if b2_all len l (cs_avail_in (ds_strm X)) then 1 else 0)
    /\ (forall r : reg, reg_in r [11; 12]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X ln len l HDI HFR HRG P9 Hl Hl'. open_frm HDI HFR. open_di HDI. open_hregs HRG.
  unfold b2b_pc, b2_all. rewrite (proj2 (Z.leb_gt l len) ltac:(lia)). cbn [andb].
  destruct (Z.ltb_spec len MINB) as [T|T].
  - run 6%nat [false] [RVal (EVar 35)] [(9, EVar 34%nat)] [(34%nat, 2 ^ 31); (35%nat, 32769)] [len; MINB] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  - run 6%nat [true] [RVal (EVar 35)] [(9, EVar 34%nat)] [(34%nat, 2 ^ 31); (35%nat, 32769)] [len; MINB] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x194: the break test (len < min_block here): a2 = (flush <> 0) (SP+32) & ((flush == 4) (SP+48) | len <> 0) & all;
   beqz a2 -> +0x3a0 (out), else +0x1b0 *)
(* ------------------------------------------------------------------ *)

Definition b2d_brk (len : Z) (all : bool) : bool := (flush =? 0) || ((len =? 0) && negb (flush =? 4)) || negb all.
Definition b2d_pc (len : Z) (all : bool) : word :=
  if b2d_brk len all then ((waddr! (AddrP.f_deflate_stored + 0x3a0)) : word) else ((waddr! (AddrP.f_deflate_stored + 0x1b0)) : word).

Lemma b2d_194 : forall regs m1 m X ln len (all : bool),
  DI m1 m X -> FRM ln m1 -> HREGS regs -> getr regs 9 = zw len -> getr regs 11 = zw (if all then 1 else 0) ->
  0 <= len < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x194)) : word) m s6p_rom) (mkst R (b2d_pc len all) m s6p_rom)
    /\ HREGS R /\ getr R 9 = zw len /\ getr R 11 = zw (if all then 1 else 0)
    /\ (forall r : reg, reg_in r [12; 13]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  ltac2:(KReplay.run1z (kr_t_DeflStored6p_1 ()) [] "#2DXp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng00VoS1CQ1Cg00cUS1Dg005NS1Ep,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006WS1Fg0086S1Gf5f4f3O<g03WOS1Hf3f6O2g009RS1If8O1g00:lS1J!tw%;FS1Kf9g00<GS1LQ!v%$<jS1MQ11Q!uh%NO1S1Og00=HS1Pg00=dS1QQ15Q1OO2dO3!t/$>GS1Rf4O1O3Q!t+$Q1Kf:Q!sz$Q!su&!w3$SO1S1TQ1PQ!sk&T!sk&Q1RQ1DQ1Cf4!sW$3!t{$FaS1Ui203alln01120000!s'$O1O3g00EjS1Vg00FES1WQ1U!ug&J:S1Xf6g00JVS1Y!sx$!x9,Z!ta'!s%+!s?&[O1S1\O1S1]O1S1^O2S1_O2O2g03Xgf8f;f:f9f5f4O6Q1Hf8f:O2Q1Vg02>6S1`g00MPS1af;g01HhS1bg01B@S1c!wv$!tU'!s%/4O1!tJ%d!s/'eO2S1f!sR$!z,$gO2S1hg014<S1iQ!s%7g014[S1j!sg%kO1S1lO1S1mO1S1nO1S1oO1S1pO1S1qg02\DS1rg00@Q!t5$!{2$sg00K3g00C6S1t!y{$!t`$2S1uQ1YQ!vT&!{Y$vO2S1wO2S1xO5Q1VQ1`Q1af;Q1bQ!u1&!|3$yO2S1zQ1qf9!sN;!v#+!wL,{O1S1|O1S1}O1S1~O2S20Q1qp,5flush!sq8sO2S21Q1q!y\%g02:jS22!sZ'Q1UO2S23Q1U!yu'n0100!yf+S24!tq;d!u|$25Q1qg03ZDg03[UQ1cg03\g!vG&!sO$4O1S2!z?%WMS27!vc'2O1S28O5!uu9}O1S29O1S2:O2S2;!u:+Q!u5/M!}F%2<O2S2=!u:'Q1U!u=3>O5O2!s$%g00ZDS2?Q1>!s%$Vg00Z^S2@Q1ag00[aS2Ap,2fxf?!}a$<!wX-1!s+-2!|8-!s2%]O1S2B!zp%!w{$2C!s3,!s7%DQ1PO3S2Ef=g00\bS2FO5Q!t?'0g03^KS2Gf:f9O2f=Q2FO5O3!wH$If0O1!s0$!#3Q&0!#3Q&O!s|&HO2S2IQ1Rf:!#3{$!sS7T!sS&JO2S2K!#3h+9!v]1!#3\1Q16Q15O1S2L!sz$Dg00d5S2Mf0g00e<S2NQ2L!#52,|O1!t7&OQ!sB31Q!{5$2P!sJ+Qg00e\S2RQ2LO1O3O3S2S!wr$f<S2TO3S2U!uB,2f!z:$VQ1KfAf1O2O3!#9;$i211rpB1121!x]'i221RpB0122O2f0!z+&=Q1h!yi$!}a0>Q!}N%<!s;1!|v<>Q!|k%!|41>Q!{|$Q!{C->Q!{$%!zF/!sW,?!tE&=!sl/?!tE=?!tE8?!tE5?!tE4Q!{^-Q!{Y$!z;+CQ2EfAQ!zO1Q2Gf>f=O2!s@&!zJ9!z2%>!z21!yr/=!yrA2LQ!xM+!xD%E!xD/!x?1!x:4A!v]&?!v+/B!v]=B!v]8B!v]5B!v]5!sU+C!t-=C!t-8C!t-5C!t-2!wc>GQ2EfE!wc6BfAO2!s@&!wc?B!wc=A!wcSI!wcNE!vF=F!vF8F!vF5F!vF3!sS+G!si8G!si5G!si0!w/>KQ2EfI!w/6FfEO2!s@&!w/?F!w/=E!w/SM!w/NI!v%8J!v%5J!v%1!sQ+K!sQ5K!sQ-!vR>OQ2EfM!vR6JfIO2!s@&!vR?J!vR=I!vRSQ!vRNM!ui5N!ui-fJQ!#K8GQ1FQ1GfPfOfNO<!#?8$LOS2WQ1a!#CU3!s+/!s%2}!#>j0X!#>{0O1S2Y!su7!s/$2XO1S2Z!sW3[!tN9!sO5\g00NW!uW=O6S2]!u|1g00O`S2^g00P=S2_!#C{&!#Bl$`fPfOO;!v+%Q\S2a!vhMQfPg00ReS2bfOO1g00T?S2c!s2&UWS2dfOO1Q1tfOO1O?!yQ'CQ27!s?$!#E<+!ym+Cg00XgS2e!sG%e!sG-!s`%_!s?%!u='O3O!#;xBTQ2EfR!{^6OfNO2!s@&!{^?O!{^=N!{^SV!{^H!zR%2YQ2[Q2\Q!xA3Q2`fRfQ!w}$Q!wxOTfSQ2bfRO1Q2c!s,%d!s,$1tfR!wi4R!wi:Q2e!sB%!wd7R!wd8!tvRUfTQ2bfS!tv%!s,$d!s,$1tfS!tv4S!tv>S!tv;S!tv5!yZ>XQ2EfV!yZ6SfRO2!s@&!yZ?S!yZ=R!yZSZ!yZI!w6NWfVQ2bfU!w6%!s,$d!s,$1tfU!w64V!w6>V!w6;V!w66!s{/W!s{>W!s{;W!s{3!x1>\Q2EfZ!x16WfVO2!s@&!x1?W!x1=V!x1S^!#;EH!v;'Y!v;>Z!v;;Z!v;4!s]/[!s];[!s]1!vp>`Q2Ef^!vp6[fZO2!s@&!vp?[!vp=Z!vpSb!vpOef]!uu;^!uu1g00f\!#73C`f_f=!#?:&gaS2f!sY/f`!sR'f_O8!sK%hlS2gQ1a!sB%f_O4!s>%j6S2hf_!vJ$g00kMS2i!sM'p!sM,lVS2j!tY+f`!ve$g00m]S2k!sz%g00naS2l!w$%2kf`g00oiS2mp,1pO1Q2!s\$=g0116S2n!uy$A!sw&0O1g011OS2oQ1@O1S2pO3O1S2qQ!sP'!w8$1Q!s?%!#U-&31x!wB$!#8F%!s$'!tP$!v21a!v2+`!v2$Q!v,%!s=$f`!u^$Q2hf`!yL%!u{%a!sV&!sC%!uv-a!u[+!sf$Q!ul-aQ!ug3Q!u;/c!u;4!u65!{i>eQ2Efc!{i6`f_O2!s@&!{i?`!{i=_!{iSg!#8fH!wN1c!wN+b!wN/d!wN$c!wN+c!wN/d!sV$c!wN5d!w=+d!wN3d!wNAf!wNG!tl+e!tl$d!tl+d!tl/e!tl$d!tl5e!t[+e!tl3e!tlAg!tlD!y:>iQ2Efg!y:6dfcO2!s@&!y:?d!y:=c!y:Sk!y:I!w+$g!w+$f!w++g!w+/h!w+$g!w+5h!vs+h!w+3h!w+Aj!w+E!tW%h!tW/i!tW$h!tW5i!tF+i!tW3i!tWAk!tWB!x[>mQ2Efk!x[6hfgO2!s@&!x[?h!x[=g!x[So!x[Ihfj!vo/l!vo$k!vo5!v^,l!vo3l!voAn!voC!tK+!sl$fl!tK5m!t:+m!tK3m!tKAo!tK@!x:>qQ2Efo!x:6lfkO2!s@&!x:?l!x:=k!x:Ss!x:I!vc$o!vc$n!vc5p!vR+p!vc3p!vcAr!vcA!t62q!s}+q!t63q!t6As!t6>!wq>uQ2Efs!wq6pfoO2!s@&!wq?p!wq=o!wqSw!wqI!vN-s!v=+t!vN3t!vNAv!vN?!sh%u!sy3u!syAw!sy<!wG>yQ2Efw!wG6tfsO2!s@&!wG?t!wG=s!wGS{!wGIkfw!v93x!v9Az!v9=!sf%y!sfA{!sf:!vw>}Q2Ef{!vw6xfwO2!s@&!vw?x!vw=w!vwRp+01@!vzK{!v%A~!v%:f!#[pP~f}Q2bf|O1Q2c!s,%d!s,$1tf|!#W`%g0121S2rQ1af~g0134S2s!ti&!uw+iQ1jO1g015:S2tQ1CQ2bf}O1O2g016LS2u!s:/O7!wp$!sy+7^S2v!sy'ZQ1kQ!sj&c!sV%Q!se&c!se98dS2w!se7d!se1d!se-g019jS2x!sj&0?KS2y!sj%!vI&1SQ1t!sX$6!sV%;5S2z!sV$!sH$!sD'!#Pb$1<>S2{!sA23!sA%=PS2|!w[L!y=%~!sj'<g01>]S2}!sN$!va&!v%&!uI&!sQ'!#|d'!#8=@p+01CQ2Ep+01!#{Q6}f|O2!sC,!|+?}!|+=|!|+V!#{WH!xg$!tn&!zG:!xo'b!vk$!xr/!s8,!y\-p+01BQ!zA:!t8$!zD0!s8+!si5!zE9!si4d!si3x!si,!zD6!sT'6!sR$z!sR'!z&'!sE'!#@?${!sB8!#7I$!zDQC!t`%!sk,<Q!zE,!s:&!v,,!uL,!sX-!zQ1!vK/C!w6?B!w64B!w66C!w6?B!w64B!w66C!w6<B!w64C!vr/B!w61!sB4!w6WD!t`%!sk,!w63B!w6+B!w6+B!w6+B!w61!~_AG!~_&!$&M5!sr$p!x/$2!sI,!~e>!uj0!~h4!sp$!~kVI!~kQE!yf?D!yf4D!yf6F!yf?E!yf4E!yf6F!yf<E!yf4F!yJ/E!yf1!sB4!yfW!s'$F!sk-!yf3E!yf+E!yf+E!yf+E!yf2!vI/G!vI?F!vI4F!vI6G!vI<F!vI4G!v,/F!vI1!sB4!vIWH!t`%!sk,!vI3F!vI+F!vI+F!vI+F!vI/!}/AK!}/&I!}/9Fp!w@$2!sI,!}/BF!}/@E!}/VM!}/QI!xy?H!xy4H!xy6J!xy<I!xy4J!x]/I!xy1!sB4!xyW!uz$J!sk-!xy3I!xy+I!xy+I!xy+I!xy0!u\/K!u\<J!u\4K!u@/J!u\1!sB4!u\WL!t`%!sk,!u\3J!u\+J!u\+J!u\+J!u\,!{UAO!{U&M!{U9Jp!vQ$2!sI,!{UBJ!{U@I!{UV!$5bH!x4+M!x4<L!x44N!wp/M!x41!sB4!x4WO!sp$!sk-!x43M!x4+M!x4+M!x4+M!x4-!u-/O!tj/N!u-1!sB4!u-WP!sp$!sk-!u-3N!u-+N!u-+N!u-+N!u-'!z:AS!z:&Q!z:9N!uy%2!sI,!z:BN!z:@M!z:VU!z:I!w^'Q!wB/P!w^1R!sB/Q!w^ZS!sp$!sk-!w^3Q!w^+Q!w^+Q!w^+Q!w^+!te+S!te/R!teZT!sp$!sk-!te3R!te+R!te+R!te+R!te%!yCAW!yC&U!yC9!xo$Q!yC%U!yCGR!yC@Q!yCVY!yCI!w=$U!w=/T!w=ZWp+01V!sk&U!w=6U!w=+U!w=+U!w=+U!w=&!tGUX!tL$!sm&V!tG6V!tG+V!tG+V!tG+VO1O5!x\A[!x\&Y!x\9V!u6%2!sI,!x\BV!x\@U!x\V]!x\I!vwQZ!uG%!vE%X!vw$1Vg01?gS2~!sG$!uT$!sz&!s6+Q2jg01A6S30!t1@!t#&YO1O8!w+$!si%!z:%k!s3$Q!$iG'FO2S31Q1FO!#cd2p+01\!#s}A!x}0Z!x}+Z!x}+Z!x}+Z!x}E_!x}&]!x}9!vU%!x}%]!x}GZ!x}@Y!x}Va!x}E!sB%f0Q!x9%\!x92]!x9'Q!x4I\!x4'^!sd%!x4-]Q!x#=_!#uAB!t`,^!t`R]!t`'_!sd%!t`-^!t`>`!#uk?!y_0^!y_+^!y_+^!y_+^!y_Ec!y_&a!y_9!vi&2!sI,!y_B^!y_@]!y_Ve!y_M!wp,`!wpR`!wp'!vt$a!wp/a!wp>c!#w5B!tNKa!tN'!x:$b!tN/b!tN>d!#wb=!y>0b!y>+b!y>+b!y>+b!y>Eg!y>&e!y>9!vU&2!sI,!y>Bb!y>@a!y>Vi!#3wN!w^Kc!w^'e!w5$!w^/e!w^>g!#y/Ap+01f!sf>h!#y/;!xD0f!xD+f!xD+f!xD+f!xDEk!xD&i!xD9f!u^$!xD%i!xDGf!xD@e!xDVm!xDO!vv$h!vv>k!vvIi!vv+i!vv+i!vv+iO1O5g01B]g01C8S3!v>$kO1g01DQS33!s5&f>O3Q!sC/Ef!s5&lO1Q!sM%lO1f?O3!s4-!}p3l!tZ+l!tZ+l!tZ+l!xR$!w7&C!#sL/m!#]`$^Q1Z!$Os,2S34!wi,C!#hC/!sX&!$PG7!#^a,!sM&e!sM2g01FAS35g01GOS36!tp&mO1O1Q!s5%!sW&1S37!t'/1bg01IES38g01IeS39Q1Cg01JES3:!sm/O2O1S3;g00AYS3<!sA/S3=O2Q1bQ38Q!sf$Q!sa%!tA'O2S3>O1S3?Q!s_%!s?/@!t\&WQ1UQ!so%WQ3?Q3;!z&'O!#TjB22!|Y%20!|Y9m!wt%2!sI,!|YBm!|Y@l!|YU24!#HoG!y_5o!x^$!yM<20!yMH!sM'!yM3Q35!y4&!sJ&1Q!y43!xB3!sO'!x}%A!x?&!s<'S3BO2Q!xB2B!xB,A!xB0!uH81!uHI1!uHF1!uHK1!uH,C!uH,!$l6$3D!uH5D!uH,C!zbK6!zb&4!zb821!vb%2!sI,!zbA!tl$!zb<20!zbV8!zbU!wx$3!wxI4!wxF4!wxK4!wx,E!wx,!s<$S3F!wx5F!wx,E!z@>!tw$5!twF5!twK5!tw,G!tw,!s<$S3H!tw5H!tw,G!yoI:!yo&8!yo95!v7%2!sI,!yoB5!yo@4!yoV<!yoU!wO$7!wOF8!wOK8!wO,I!wO,!%Fu$3J!wO5J!wO,I!yF2!tN/9!tNK9!tN,K!tN,!s<$S3L!tN5L!tN,K!xuG>!xu&<!xu99!ud%2!sI,!xuB9!xu@8!xuV@!xuK!v~/;!v~K<!v~,M!v~,!s<$S3N!v~5N!v~,M!~l3!t/8=!t/,O!t/,!s<$S3P!t/5P!t/,O!x,EB!x,&@!x,9=!uC%2!sI,!x,B=!x,@<!x,VD!}|N!v_8?!v_'!v\,!s9&!vY3!sE'@!sE&!ve&!sx4!sF&!s&$2!sf6A!sfBA!sf,!wdAF!wd&D!wd9A!t[%2!sI,!wdBA!wd@@!wdVH!wdI!v>1C!v>BD!v>,g01K`S3Q!#7J,bp+02!$4X$1C!$'i'2G!$A_;f0!$AO-2!$1^%i241z!tr$4ftQ34fEO6!st,F!$BU<34!su0!$5x&!tr0c!t7+!tr0H!$7f1!th,!sW$G!sq%!tc&q!#@j+fB!tj/G!$8T3!sN'!st0F!tg7d!t6+!tg0!$/F2!tg,!sW$H!tg0n!#;b+f?!tg/H!$043e!tg2!tM,O7g01L<!#m0B!%>k$p,2ra!#m=-,2HHO<!{0$!}4%F!sD$!yj$!sN&!%TA&2BO1S3RO2S3SO2S3TO2S3U!sa-Up,1!s@$!s5%b!$%d$!%W11!%7V1SO1S3WO1S3!%7B43YO2S3ZQ!t=%[O2S3\!t='XQ1U!yp+O2S3]!tB%!z+,34O2S3^!sd$O2S3_!tx/!xg+!|K%1b!xx,!s^%`!s^+a!s^1w!s^3!wo'!#V'%!#@{'!sc$b!sm+c!sm1m!u0,d!sp'!s:&Q2`O2S3e!un&fO2S3g!sd1y!tS3y!|q-!w4/[!vi'h!~h%S3i!t`+j!sz/g01MOS3k!yI$!t$-!s8+Q3@O2!sb+l!s_/NUS3m!s_-X!s_$!s8'!|?&37O2!sg-nO2S3oO2S3pO2S3qO2S3rO2S3sO2S3tO2S3u!#8a$3UQ3u!#8+@N!#8+%L!#8+8I!}0%2!sI,!#8+AI!#8+?H!#8+UP!#8+G!ua%1VQ3\Q3t!ujAR!uj&P!uj9M!uc$!uj%P!ujGM!uj@L!ujVT!ujI!ua$1VQ3_Q3s!ujAV!uj&T!uj9Q!uc$!uj%T!ujGQ!uj@P!ujVX!ujI!ua$1VQ3aQ3r!ujAZ!uj&X!uj9U!uc$!uj%X!ujGU!uj@T!ujV\!ujI!ua$1VQ3cQ3q!ujA^!uj&\!uj9Y!uc$!uj%\!ujGY!uj@X!ujV`!ujI!ua$1VQ3gQ3p!ujAb!uj&`!uj9]!uc$!uj%`!ujG]!uj@\!ujVd!ujI!ua$1VQ3jQ3o!ujAf!uj&d!uj9a!uc$!uj%d!ujGa!uj@`!ujVh!ujI!ua$1VQ3lQ3n!ujAj!uj&h!uj9e!uc$!uj%h!ujGe!uj@d!ujVl!ujIlQ3ng01OZS3vg01PjS3w!#F=%jp,1SQ3Yg01R5S3xfnp+01bQ1Pg01SFS3yp-0Q1CQ2Rg01SbS3zO1g01TNS3{Q!s3'nS3|Q1Cf1O2S3}g01ULS3~Q1C!sE$UjS40g01VNS41!s;'W9S42g01WXS43Q43g01X8S44g01XXS45Q!sQ&Q42Q!sG$Q!sB$Y<S46!sB;`S47!#pa$ZKS48Q1C!%rB$49g01ZnS4:g01[US4;!sA$3O2S4<O4g01\8S4=O7S4>g01\XS4?!t27f3O6S4@O7Q2oQ43O1Q4>O8g01]<!sU,4O2S4Ag01]^f0f2g01^PS4BQ1Dg01^jS4CO2S4D!x9$Dg01_Jf0f2O2Q4CO3dg01`6!u/%f1O3O4S4Ei254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!xp$8i294__p!s4%9S4F!x>&1!#DC%f0O2S4Gf!#Dv&U!x3$4H!yj-8!s+$9S4If0Q3[p,1SfKO3i2:7__arith!tG$:i2;;liafast_de!tk%;Q1PQ!y[-!yI$Q!yQ&Q3}Q!y=&Q40!w87Q!xw9Q4@Q!xu9Q!xp'`US4JQ1CQ4<Q!xy%3YO2O3S4KQ!xv$a8S4L!sG$!y?%ZO2S4MQ10Q2BO1O3S4NO4Q4=O7O7S4O!xa,!tF>Q!t'$Q!s~&MQ1<O3S4P!sn'8Q4AQ4E!x6%!x&%!wy%!wq%!wi%!wf+f1!#IO$f0!u1$!#H^&4Q!s=&1!s=%1w!#~Y&!ws/f0Q3V!wp'!we%!wV%O:!$>X$a[S4RQ1WQ3Zg01b5S4SQ3wO1O2Q!s>$g01c:S4T!s;$!#P<$!sT$Y!|a&UO2!sQ'!si%d?S4V!si0Q1bQ!s9&!#L\%!#eZ%4WO2S4X!s|&!sq%O2Q3vQ!#4F'k!#Mz-Q3xfop+01_!yd%Q4FQ!zK%f!sM+f<!u^1g01eG!#SW%3HWF!#]K+!#6d%!%KT+2Q1X!s5,!#SL&y!td&!z~/!{%5g01fWS4Y!yw$|Q1Cf!wj$Zf1g01g5S4[!yA$O4!{O[!#4784O6S4\!zJB!{e&g01gS!s1$!#5M$!&-s%2!{_&2<O2S4]O3O3S4^!z}$!{_,!{\J!s]%!{NKi2<4__x!#:A$<!{\1!{_$2!{_+2^f!%e%$!{f+!{c+2^f2!sA'!{j8<!{p,d!xM-!yG+=O4!yG/i2=1H!s1$=!|2$!{B'eQ!|$2Q!{{&!#Up,Q1WQ2`!|$&_!|$/eQ!{{34X!s_/!sT%O2g01h6S4`!tG-Z!#Uy&1!#Z53!s85NO1S4a!#Z62!#Z@,4b!}M,!&'X4!&'R1!s+$!suAc!}t0!u&,2Y!~]/2YQ!~K%d!~K2S4ef!#cq$iDS4fQ4eO1Q!uu0eQ!u%-4c!vS5!sO,!tB-4d!v|7S4gf!s6$fQ4g!}k$jT!#_ld!#_-$!%x%%!#_l$!&0i%26O2S4h!#DJ$H!%10Np+030p+02o!#eA%n!$5-&!s0%d!s0'!#g\$n!%a|&!#bn&30!%%rG2!$-k$!#fR-!s8$!$v7030!$vz=!si1c!si>!$m\;!si1d!si3x!si,!$ep8!sT$!$ep/30!sI$!sE-!$_0+!sB53!sB$!$SpO31!t`%!sk,!$Wi12o!ww+o!ww+o!ww+oO!%1EN34!#KI$32!#KI8o!xr%2!sI,!#KIAo!#KI?n!#KIT36!#KIG!x}+2!z]H31!z]3!s8%!yr23!z]>32!z]3!s8%!si5!z]<!si1d!si3x!si,!z]9!sT$!z]13!zA-!sE$!z]-!sB4!z]W4!t`%!sk,!z]232!z]'!s0%!uL'!sX-!%1Q;34!w6?3!w643!w664!w6?3!w643!w664!w6<3!w644!vr/3!w61!sB4!w6W5!t`%!sk,!w633!w6+3!w6+3!w6+3O!%1QL38!~k&6!~k833p!x/$2!sI,!~kA!uj,!~k732!~kV:!~kQ6!yf?5!yf45!yf67!yf?6!yf46!yf67!yf<6!yf47!yJ/6!yf1!sB4!yfW8!t`%!sk,!yf36!yf+6!yf+6!yf+6O!%1Q;38!vI?7!vI47!vI68!vI<7!vI48!v,/7!vI1!sB4!vIW9!t`%!sk,!vI37!vI+7!vI+7!vI+7O!%1QJ3<!}/&:!}/97p!w@$2!sI,!}/B7!}/@6!}/V>!}/Q:!xy?9!xy49!xy6;!xy<:!xy4;!x]/:!xy1!sB4!xyW<!t`%!sk,!xy3:!xy+:!xy+:!xy+:O!%1Q93<!u\<;!u\4<!u@/;!u\1!sB4!u\W=!t`%!sk,!u\3;!u\+;!u\+;!u\+;O!%1QH3@!{U&>!{U9;p!vQ$2!sI,!{UB;!{U@:!{UVB!{UI!x4'>!x4<=!x44?!wp/>!x41!sB4!x4W@!sp$!sk-!x43>!x4+>!x4+>!x4+>O!%1Q73@!tj/?!u-1!sB4!u-WA!sp$!sk-!u-3?!u-+?!u-+?!u-+?O!%1QF3D!z:&B!z:9?!uy%2!sI,!z:B?!z:@>!z:VF!z:I!w^'!%Sw-3!%T;03!%P'-3!%P'Y3D!sp$!sk-!w^3!%P''3!%P''3!%P''3!%P''!te,D!te/C!teZ!x4$D!sk-!te3C!te+C!te+C!te+CO!%1QD3H!yC&F!yC9!xQ$B!yC%F!yCGC!yC@B!yCVJ!yCI!w=$!%OA-3!%OAY3Hp+03!$qL%3!%Kv53!%Kv'3!%Kv'3!%Kv'3!%Kv%!tGVI!tL$!sm&G!tG6G!tG+G!tG+G!tG+G!$q;C3L!x\&J!x\9!s'$F!x\%J!x\GG!x\@F!x\VN!x\I!vwQ!y^%!vE&!%K=$1V!%+9$3K!uO$!su&!s6+!$w]K3J!$w]%3L!sd%!z0%k!s3$!$r}<3M!%1:M!tb$!xf%K!xf+K!xf+K!xfEP!xf&N!xf9!v>%!xf%N!xfGK!xf@J!xfVR!xfE!sB%f!%1:%3M!x#2N!x#RM!x#'O!sd%!x#-N!x#>P!%1:K3O!t`RN!t`'P!sd%!t`-O!t`>Q!%1:K!t`$!y_%O!y_+O!y_+O!y_ET!y_&R!y_9!vi&2!sI,!y_BO!y_@N!y_VV!y_M!wp,Q!wpRQ!wp'S!u`$!wp/R!wp>T!%1:i3R!tN'T!tS$!tN/S!tN>U!%1:I3S!y>+S!y>+S!y>+S!y>EX!y>&V!y>9!vU&2!sI,!y>BS!y>@R!y>VZ!#3wN!w^KT!w^'V!w5$!w^/V!w^>X!%1:D3W!sf>Y!%,BG3W!xD+W!xD+W!xD+W!xDE\!xD&Z!xD9W!u^$!xD%Z!xDGW!xD@V!xDV^!xDO!vv$Y!vv>\!vvI!%GI'3!%GI'3!%GI'3ZO!%1:$kdS4i!#@EB!#{x=Q1k!$/o$g01m3S4jg01m^S4k!s?$q!$0Q$1ZQ1gO2S4lg01n6S4mg01n[S4nQ1CQ4kQ38Q1Xg01o:S4o!s`$ZQ4BQ!$6|%Q1qQ1g!s7'!so$pO<!$9&3!$0`%!$0^+!$-X?Mg01o\S4q!$85&!s~$r!$-h%!$-f:Q4lf0!$,3$O4i2>7!$:u%!s9$>O>Q2k!ve%g020CS4s!t%$Cg020`S4tg021<S4u!s<%O2S4vQ1kg021\Q1F!wA%2sp!wF1O6S4wg022iS4x!s`%Q1UQ1UO4S4yO4S4zO3g023IS4{!sF&4zO3!yS%1VQ1W!#wB'g023fS4|Q1<!$=v$}!wh%4}Q3^O2O2S4~f4f1f2f1!sG$50O2i2?2Hx!zh$?!s+$!t#$4~!zT0!%I|1!sQ$!zT$!yubl!$8$&jQ4k!s5$!yk'!'/X$!'7n$51!x/%52Q4mQ!yn1Q4oQ1lQ51!yX&51!yi,!y^e8!sy+4qQ!yVE52!yV,!yK4Q!yF'Q4tQ4vQ1lQ4wQ!xR$53O3Q!xM+53!xM2!#p|&!x>/`!x>$54f6f1Q50!#3r%!x0-54!x00a!x0zm!x01m!x0+2<!w{&5!w{:mQ2<!w{&2<!w{o]!wsJ5!wsOm!ws,6!ws06!ws2w!ws6b!ws%7f8!ws;7!ws0c!wszo!ws1o!|}0{O1S58!w{&9!w{:oQ58!|x'8!|xu8!|xL9!x'Oo!x',:!x'0:!x'2y!x'6i!x'%;f:!x';;!x'0e!x':g024PQ1F!x&/!#8]3p,2HLO8!$pM%!$l\,g025_!sdLWQ1Z!$op,g026o!scRv!sc-8?!scK3]p+03aQ1Ip+03j!#Ba-!#Ad$k!'@a&g!'@T$5!~Y$Rp,1!#H>1!sU2Z!sU&=!sU$Q1fO1S5>!sW>MQ3WO1S5?!s_&@!s_&!$uK5!$A7,!$u;55AO2O1S5B!t;>~!t3&C!t3&!'O{1!s%42BO1S5D!t:5E!s,%FO1S5G!uT@11Q1|!sT%H!tL&I!tL,2Q!sq'JO1S5KO3!sn<2Q2P!sQ%L!sn&MO2Q5BO!&`0Ep+03m!#Hp%k!#Hp8hp+03g!#Hp$k!#HpFh!#Hp?g!#HpU!&`HH!v>/mQ!zVBnQ!zH$!z@7nQ!z&$!yF7nQ!y8$!xH7nQ!x,$!wp4nQ!wU5!sa2o!tZ=o!tZ=o!tZ=o!tZ:o!tZ3!y/@41!y/&o!y/9lp+03k!y/%o!y/Gl!y/@k!y/U43!y/S41!w2<42!w2<42!w2<42!w2942!w24!s_23!t==3!t==3!t=:3!t=1!xGA5!xG%43!xG840!x@$!xG$!sI&!xGA40!xG@o!xGV7!xGT5!vm=6!vm=6!vm:6!vm2!s]27!sx=7!sx:7!sx/!weA9!we&7!we94!w^$!we%7!weG4!we?43!weV;!weT9!vP=:!vP::!vP0!s[2;!s[:;!s[,!w'A=!w'&;!w'98!v|$!w'%;!w'G8!w'@7!w'V?!w'T=!v3:>!v3,g029N!tu$!%4V$4O2S5NQ1XQ24!$jk$5OO2S5Pg02;G!sO->O2S5Q!sO$>!sO&RO2S5S!u[$!t;-BQ2JO!'l3,!%XvB!wk?!$,m%4!$,m31DQ1=g03_fS5T!vK%!}]$!'cA12!$^p62Q!#C?4!#CE&U!#Ax%V!sq:!#D'$!'ch25W!s]&X!'eY0!u1,!ySB!$/U<f!$IFU4!$/REi2@3P1!#LN$@!{K%!x3/A!x3$S5Y!#Ef&!#Zg%ZO3Q!w7%=Q4CO2Q1DQ4BQ1D!#\}$[!sk$D!sI&>!sI$f0O3!y:'!s@'@!s@$S5\!sC$!xq@!&X#%4E!xq8f2Q5VQ!w>7!&X4&S5]!wA@!$s;$5^!wD05ZO3S5_!v|9!&Wo5S5`!w#5A2Eb!sE$Af1!ut0?!ut&aQ4C!}H$DiS5bg02EJS5cg02FRS5d!$47$4Cg02GXS5e!uK$g02H\S5fQ1CQ2NQ1Cp,1S!s0%Q1f!s9&!w#$!s:&!yR&!s4%2>!s/'4Q2RQ1CO!'hD$5gO3S5hO3O3!t^$I9S5i!s0$J@S5j!#i%$4!$45'4BO1g02KMS5k!s5,LmS5l!vp'4S5mg02NMS5nO4S5oO3S5pg02OQS5qg02PYS5rQ!'ts9!s%XqO1S5sO1S5tO1S5uO1S5vO1S5wO1S5xO1S5yO1S5zO1S5{O1S5|O1S5}O1S5~O1S60O1S61O1S62O1S63O1S64O1S65O1S66O1S67O1S68O1S69O1S6:O1S6;O1S6<O1S6=Q2:Q1qQ!uO/!s@%>O1S6?O1S6@O1S6AO4S6BQ2NQ5cQ5qQ6=Q1s!s`,!sK%CO1S6DO4S6E!sP%g02QaS6FQ4Cg03aBS6Gg03b4S6HQ6HQ6Dg03c<Q6Ag03dDg02S[S6IQ1UO1Q5rQ!tS%J!zd%!s7$!t_$KO2S6LQ!sO&O4S6MQ2RQ5c!{~$6NO3S6Og02Z5S6P!zR'!'[v'Q2>p+03dg02[?S6!%N=$>!z8$!%bJ$>f0O3!{z$4!#]R%1!%#6@!#\S?<g02[]S6RQ4<!#\PA!tB$8S6S!t[+f0!tZ%1!s>$Tf0Q2>O1!#\s$!s+$;Q1r!u4$YQ1ZQ2^Q1gQ38!yp$O2O2S6UO2g02\dS6VQ2>Q6U!uII!$y0P>!uzCQ4qQ4M!uu&S6W!$x=-!sz`!$xW'!$xYCS6X!vu$VQ4GQ1Xf0!#>P$6Y!#C/$4HQ1Xf1Q1wO!#v;'!w>'Z!w>$f6O2!w@/O3O6O8S6[Q2?Q3{!'GL$6\Q6\!#7>&?Q6\O1S6]g02`1S6^!zJ&D!#[[$g02a1S6_Q!#6#$FQ!#5zDAQ!#5I&Q5iO3Q!#5?'C!#5?'CO1Q!#5:$!s0$l!s0&O4S6`Q5nO4S6aQ6=O2S6bQ2:O2O1Q1qO4g02b5S6cQ6\f0O2S6d!#Bp%Cg02bWS6ef0O1Q6_Q6aQ6AO2O3O2i2B2bs!w#$BO2eQ!#8Q+Q5oQ6BO4eS6fQ5bQ5cQ5pQ6EQ6NQ!}K/!'j&%Q24p+03iQ!}F&4!}F-4!}F46SQ!{s%4!{s64Q6UO2Q6V!s1%!sY'XQ!x6%4f7!x69gQ2?Q!x-/6]Q!wy3Q6bQ1s!vR+Q!vC,Q!v>1D!v>%!v8<E!v8$h!v8-!#4q'g03eLS6i!++'06jg03enS6k!t>%!sD/3S6lQ23O2S6mQ23Q1DQ6kQ6l!'jI$p!#?x$!+,4+f1Q!++v;6nO5S6o!#Gk+!#CX'!sX<p!#i,$6p!|_$O2S6q!#>y$g03fQS6rQ6rf3g02CES6sQ22!{S%1UO2g03fnS6tQ2=O1S6u!se%vQ6tQ!zr$2S6wQ4C!zG,3gLS6xQ6x!tf&4!tf>yg03gjS6zQ2>!sU%g02BhS6{Q1U!v3$O!#F#1!se-!tX%!'##'O2!w-&}!#AT$!s+$=i2C3F32!s3$Cf1!w89UO5S6~!vo-UO2S70!#k4%1ZO2S71O2S72Q!xb-2<O2S73Q!x]42<O3S74Q2=O2S75Q2=!x]&74!tK,MQ!+0W,f1!u\<S76O5S77!x]6!sX<8!x]%78!x]'79!#DX%!xX$Q4CQ!xT+L!ud$Q6tf!vb$S7:O2S7;!xN-7<!xN-Q!xI&UQ6z!xO,!tX<!up$1CQ!x?+MO2S7>!xB>S7?O2S7@!xE37!x?%Ai2D2H!#8E$Di2E3F4!%1V$Ef1!v~9!sm&5S7B!vb-!t''S7C!#u?&!t^$!xZ$DO2S7Eg02CcS7F!u0&LO2S7Gg02DES7H!y2%!s>&Q1W!vi/{!s@,O3S7IQ7!{C$!s[/NO2S7J!s^&N!z/&K!wk<P!sH&L!w]/!vi$N!s8/O!wo<!uU&78O2S7PO2S7Q!w#4R!#Jt+!tu'OO2S7SQ6i!tS/T!{X,!s<'3Q7!v=$U!t~&Q!sQ&V!{_&!sT+R!t:&W!ua5f1!uA/XO2S7Y!s8/Z!uS$S7[!uV>!xE-\O2S7]!u[4^!#MQ/!tb$S!sA&_!tb&4C!t8&`!$3D&!uB$apB012AS7b!wm64C!ty/cO2S7d!s8/e!sy&fQ!tP'ei2F2e!%Go$Ff0O1Q2nQ7_O1S7gQ!t282T!sx/hO2S7i!s8/j!t2&k!t2/G1n!t1$Gf0O1i2H1bi2I1en10212H12100021012I1012GpB212!%:V$1i2J2H!to%J!#RD$!zl$O!v-&lQ7TQ7UQ!xS+7WQ!wcA!s]$mO2S7n!w^4o!w^+7_Q7bQ7fQ!s:'e!vB-!v:%7k!sC2!uT$!uJG!uD,n20!sU$!#4'%11000!s'$i2K2b!$#'$K!sa'012D!s+$Ei2L2e0!s2$L!w|+4O1S7p!#4&5UO5S7qQ72Q7GQ!~g/7JQ!~M8!~@%2T!x@%rO2S7s!xR/t!~@<U!~;&uO2S7v!v~4w!v~,S!x#6!}D:!tW'xO2S7y!tW/z!z'&{!tZ9!}?-|O2S7}!t_4~!x_2!|b;!tQ&80O2S8!#3%-8!%RB$S83Q!ss'e!w^-!|TA!s|'4O2S85!s|/6!s|&7!s|,i2M2n!xb%M!z#UQ!|89!vW;UO2S88O2S89!vR38:!vR283Q!s:'!uq587!sC2M!|3n!|,;!}D81021112I111!#x1%f<!#IV%!t@/=!s+$C!s+$I!|j'6lO1S8;!#C;5!#=n'8<Q7EQ73Q!#BI177Q!#A-12TQ7:O2S8=!x`/>!|b6!#;v&?O2S8?!wO4@!vv%!s+$D!s+$!#?e%7B!tZ$!~KC2TQ7MO2S8A!tW/B!tW>PO2S8C!tW4D!~5M2TQ7XO2S8E!tB/F!{U&G!tE9\O2S8H!~,-8I!tH&J!zJ/!t6%2T!ss&KQ3Q!s7&1DQ1Dp-0f0g03hGS8LQ3yn01!yk%!#DT$8M!xb$FQ1PQ4Cf0O6S8NQ8Lg03hdS8OQ8Jf!~]$Pi2N2H!yP%N!sZ$A!uY4cO2S8Q!uY/R!td&SQ!u''!|;2!t~2!t]&L!t]/TQ8LQ8P!tH@hO2S8U!tH/V!tH&W!tH2!}@7!|/,!#3LM!w};mO2S8X!w}/Y!w}&Z!w}/8KQ!w/$Q8OQ8Z!w&%[!uZ08SQ!sY'!vS5!v4&!sX2W!sX2!ucV!#3}X!#3:$7pQ!#<`I2TQ7rO2S8\!wz/]!};>uO2S8^!};4_!};QxO2S8`!tB/!#kx$S8b!tE9|O2S8c!x</d!tH&e!#8_/`g02cTS8f!&7t14WO1!s^%gO1S8h!#Lr%38Q8g!s>%iQ8fQ3>O1S8j!sD'?O2S8kg03iCQ1uQ1wO2S8l!#MV&uO!%f_%!s?&m!s4'x!#`$,!~;$ng02d9S8oQ1ZQ3RO2S8pQ71!t5'R!#Qb$1UQ3S!sa3q!s{'ZO2S8rQ3yg02daS8s!sr%f1O3pB0000i2O2H!#Hp$OS8tQ!sS$!t1'!s~/!sF$uQ!t\%1vO2S8v!t\,1v!t\+!%[K/!t\$w!s|&!tL%1v!tL,!tF'x!sH'm!t>1y!t>'^O2S8z!t>-^!t>,_!t>3{!t>1^!t>5|!u^0!sh0!sF$}p-0!%bJ;Q!%bE$!$Gu%f2!s62!sF+!sL3ZO4f2!s7'O4O4O4S8~!#heC!#gO?!%b%$!$TG%2S90Q6RQ49!#h[&91!#hY+!t,W9Q4qQ90!#lI&!srAg03j4S92!u=^2P!u=%3!u=0O6S94!u?D5!uVY:Q93!#ny'\O7S95!t9,!%ft85O6S96O8!s$%!%mcE!%e3%i2P4__p!#dg$P!yy01J!$&y%UO3S97!{A%f1O2!s@&3!s@$Q8L!{J&98!#Z1'f4O2S99f5O2S9:f7!{r/!s+2!%ei1!s+$Pf0Q8eQ4h!$Qa'+04_f;f?fKp+01dO8!uF$:i2Q7__sat49!s7$Qi2R!s7%5!#9U$Ri2S!s7&!#i/$Si2T!s7&!#?a$Ti2U!s7&!%m;$Ui2V!s7&!$PD$Vi2W!s7&!vk%Wi2X5cstr!t2%Xi2Y4cstr!s4$Y!#<%%!#8w180O2S9!#_p-9!#_p$S9=Q!#8I&e!#;A-!#@Y:I!#@Y+!#>+&ef0O!#B#?8!wV$>!tL/?!tL&@!tL,i2Z2n!#=P$Z!#@ck!#;M888O2S9A!#<l29B!#;J/bQ9=Q!s:'!v;5!#Zd&Q9@!sL2Z!#M4~!#M4-M!#M4d!#MwCk!#pO'!si&!xL&5\!#@l424Q!#kF,!#cD+AO!#kAA9!#KU39!#KU%!#pu$!t3&_Q5oQ6LO2!s1'!#~Q%2O3S9E!#q+3MO4eg02lHS9F!#q-$O2S9GO6O6O6g02liS9H!sX/!$$}$6BQ6OO3S9IO4S9JeQ9Jg02n0S9K!sl$!t3'DQ6aO3S9L!s^'M!s/'E!sp,!$$7'O3S9MO3S9Nf0O4Q!tG+DQ6aQ9NO4S9OeQ9Og02o>S9P!uj$!$4[&GQ5<O2S9Q!$OV,S9R!$20+!sM+=O2S9SQ5>O3S9T!sG6@O2S9UQ5BO3S9V!sG6CO2S9WQ5GO3S9X!sG6IO2S9YQ5KO3S9Z!sG6MO2S9[!t1&\!sG52HO2S9]!$4M/9^!sN6JO2S9_!$4Z$9`Q3yO2S9aO2S9bO2S9cO2S9dO2S9eO2S9fO2fIQ9PQ9TQ9ffE!s1$VQ9efA!s1$XQ9df=!s1$ZQ9cf9!s1$\Q9bf8!s1$^Q9!wY$!sJ%`Q3yf5Q1P!#@#$!s$,!tw,!wV$Q!#}i'G!#}iEB!#}i:D!#}i'D!#}i'D!#}i'DO1O4S9g!#}i$9hQ5rQ6;O1S9iO2!$<I09S!tc&9hQ6=!sD4U!sD+g02X;Q9iQ6IQ5A!#7>$jO2O1S9k!sY0W!sw-IQ5FO1S9l!t#4Y!sL1JO1S9m!sL4[Q!t'2]!s]-J!sU4_!sD-K!sD&3!&%7%!s$,S9neQ9neg02oYS9oQ9h!yX&NQ4u!#yA$0aS9!~^$qQ!$tt$9pQ1gQ9iO4Q2NQ!s=0ZQ6=!s=55?Q9j!sT6~Q9l!sT6HQ9m!s=6L!sk9OQ6J!s=6TQ6KO4Q2RQ9q!#3L$!s$/S9rO3S9seS9tQ9sQ9PQ1VQ3VQ1Xp!&XF6!s%~!s%g;O1O1S9u!$F339v!s93!sG3w!sGA!s$ES9xO1S9yO2S9zO2S9{!zD$!#x3'fO2S9|Q1XQ1fQ!sM%}O2S9~!sM/p+04CO2S:0Q1X!s3$Q1MQ9wO1S:1O2S:2O2S:!{F$7EQ1VQ5S!s+$P!#51$:4O2S:5O2S:6O2S:7O2Q9PQ3VQ9z!&2~2[p,!'XJ$hO!&2|/!&:4b!&8]J!$6N$8!zf$!u2$8!&8ZV4Q!$6E$9yO!&89>!u^6O4S:!#7g$~Q:7!s/$|Q9}!&='y!$rvD!|y3\!yq-::O2Q4:!$=h-@O7S:;!w2J9Q4:g02fm!w@'!t@%eO2O3S:<!&<sXQ1WQ::f0O!,0D$:=!{P'cf1!t&$S:>!w[;T!$pm$+01l!z<q!&AJW!v1$!&8'/S:?!vyI:!{,$!zzY!&@V%f0!&@N&:@Q1XQ:>!{4=!w9$!vZ$O2S:A!vd;O4S:BQ9PQ:3Q:6!s/$0Q:2!~a2!#3h$E!#ZJ$+04Ep+04>!wV~!wVPq!&DZ,0Q1]O1O!#VS&!&<kK!#3j,:1O2!wk]Xf0!vE$O2!#3u$:1!wg=!#7l$E!vr=O4S:CQ9PQ7EQ:5!s/$CQ7D!wd&!%#I`9!{/$!#3W'3O!um,!%#N;7C!%#N&!s+$>Q4Bg03jXg03k>O2S:DO4Q9PQ5SQ:!s/%QQ5R!yc25RQ2>f9!yT~!yT/!$IH/6W!x@IS:E!xC/!$HX$Xf!$6#$!x<5S:Ff0Q5Q!uN6!v-&!uw$9PQ5NQ5O!v-3OQ24f:!v-7Q:EQ!t&%N!sJ6O4!#JP%S:G!#JO/!#>a%g031iS:H!#JQ%H!#JQEC!#JQ:!+/%'!s0$!#JQ$E!#JQ'EO1O4S:I!#JQ$:JQ6;O2S:K!#gM$:KQ9yO!$lg&!#@u&:HQ:JQ6<O2S:L!sO&L!sO>!yv$M!sO&M!}\%!sO8?O2S:N!sO&N!$>J%!sO7@O2S:O!sO&O!sO>CO2S:P!sO&P!sO'!#J:0S:QeQ:Qeg032mS:RQ:J!#J1%4nQ1!sh$SQ4x!%2d%6;Q9yO4S:TQ2NQ!s@0<!s@&U!s@4>Q:!w,$V!s@4?Q1ZO4S:W!s@4@!s@&X!s@4C!s@&YQ2RQ:SO1S:Z!#Ig/:[O2S:\eS:]Q:\Q9PQ!#=c'1U!y0,!%cO'!s0$!y0%G!y0+GO1Q1jf0O6S:!#mL%:^Q1MQ9uO1S:_!vY%`!|V$!#NK$!t2Z!''8&O6S:a!t7&a!t7$vO1S:!%9&$:c!t7%S:d!t:_k!t5%e!t5&eQ!t,'f!t,'g!t,_l!t,%h!t,&h!t,+i!t,'j!#I;%kO2S:lO2!#Q,$46!t2,f0O2Q:`!#a[$3Q9PQ:dQ:l!sO%5NS:m!tT,!sR%c!sR/gQ:kQ1CQ:m!tq,!sM%f!sM/j!$ZN%:m!u6,!sM%i!sM'!#Wz+S:n!v42g036fS:o!#4O%J!#4OEE!#4O:!vvDO4S:p!#4O%q!zR%3S:r!w'&rQ!zJ%!zG9:oQ:q!yz-3S:s!s_&s!wd&!s_@k!sZ%t!sZ&t!sZGl!sZ%u!sZ&u!sZ1!#4'+S:veQ:veg037kS:w!vk&I!vkFD!vk;!%o|'!s0$!vk%F!vk+F!vk%x!vk$!#3^21jQ:_!s=6!&Ev%:b!sB6k!s=9l!s=%!#4E+S:!{\$zeS:{Q:zQ9Pg0394S:|!#cg%HQ:qQ4xg03:<S:}!$U@$;B!$g9&MQ3hO1S:~O3S;0Q2TO4S;1O4S;2!#=6%!wH%21O!'+>&1fQ:~O!&Xk$!#@2a!#NBO!&\g%:!#N@'sO2!#FT+!#EmN!#N++bQ:>!so%!#N&Cn!#B|o!#M9J!uj2:~O2O3!&^TO!up1@!x3&:>!x3,!up8!#M6,n!#HP3;3!}R,1bQ6_Q:q!$c,$;4!vm&!t6&;4!t6,O2eg03<HS;5Q:qQ;0O2e!$8b$Q4{Q!zZ$Q;1O3S;6g03=MS;7!{'0s!sJ08O4Q!so&8O2!#o<,101eQ;2eQ1PO4g03>QS;9!so/!#?j$!sr$O2S;:Q;1Q2RQ;:O!t#$!uW$<eS;=Q;<g03?ZS;>p,2fxQ1ag03@fS;?Q5tQ2NQ!$P3$2RQ1D!sc%!$un$?Q9pO1Q6cQ9pQ6AO2!s<6DO2!s_$!s<%!#nb%;AQ9rQ:[Q;;p+04K!#4Z?F!#4Z'S;BQ5i!#4[+H!#4['H!#4['H!#4['HO!~?$CQ5nQ2!%%8&IQ2Fg03B:S;DQ6IQ5UO1S;EQ2NQ9pQ5r!&SR%!s4+!#4k$!s9+6=!sB-l!sP0m!s40n!s40o!s40p!s4+9i!s~'J!sF,5t!t=,K!s/'L!s/'D!sO-x!s}/5y!s40z!s40{!s40|!s40}!s40~!s4/60!s40!u~,9j!s/'l!s/'m!sA35rQ66!sf07!s408!s409!s40:O!zj$!yI$3!s$aS;FQ2Rg03CCS;!#D_%6CO1S;HQ!#9n$!#HY'!#HH'!#H7'!#G~'!#Gm':YQ!#;>4!#_~$9xO1O1S;I!#;K<!sB8k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=85s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=860!s=9!xQ962!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=%!#P-0!s$cS;J!t7$}Q;0Q2RQ:}!#9K$KQ2R!#:Q%:}O2O1S;L!sF'Q!#SX%!s%$9p!#S^$;MQ4nO2S;NQ9pO2S;OQ4xQ!s4$!s/$MQ4nQ4x!sV%!#D9$O4!$u{%D!ud%!sYD2:!sY+AO4Q2RQ;O!#:d&PO9S;QQ9NQ4BQ4ug03DIS;RQ3{!$&m$2S;!vk$!s9,Q!sU$O4S;TO2S;UQ1JQ;Sg03ERS;VQ1aQ!#<b$4CQ;@Q;Ag03FSS;WQ2D!#;x%!$Fh$;BO2Q;;O5S;XQ!$++&8Q;TO3dQ4Dg03G_S;YQ16!$-X$6f1O!%6t'6f2O1f1!%8_$JQ1CQ4|f3!'/k$|f!%O2%S;Z!#Ag$!sI,2f1!sI%2f0O2!sc&6f3O1!sA$!%70%S;[Q;Z!sB&4O1!t$$!sB&g03H=!%pD%3f0n20!#@^&!%<>$000i2[2b!$<Y$[i2\2b!$2l$\!s+$GS;\Q!uM4;[pB112!s+%\!s+$GS;]f0Q1<Q2EQ1RQ2DO1S;^!%jE&DO2!uM+!sK%!uO$Q1<Q;^O2O3d!%d<%JS;_f4f3!u&&L!%;j-g03HaS;`!#N5%L!#N5EG!#N5:!+^0'!s0$!#@X$I!#@X'I!#@X$a!#Qz$;bg03IfS;cQ;QO1S;d!x8%VQ!,{e&Q!,{`$3JjS;eg03L2Q9rg03M:O2S;fQ;dO2O2Q2TO3S;g!$%<%!%<F'!&<u%S;h!#GX,1S;i!uj%N=S;j!#E>%JQ;bQ;QO4!%>n4!&?U%4!&?2$S;k!%>q-RQ6_Q!u>$OAS;l!u>&mO2O1g03PCS;nQ;!v7$Jg03QJS;o!sJ&pO!%Rh&O!%=}/!%@K/!wZ+M!wZFH!wZ;!+`-'!s0$!wZ%J!wZ+J!wZ%q!wZ&rQ!wM0!vt5O!vt's!vt1t!u#$!vo'KQ;r!vo:M!vo&K!vo&u!vo5rQ!vb%Q;nQ;r!sv&!vP9!%Cs@!'U}%4!'UZ$S;v!t:-5V!s@,O3S;wQ1!%C]=I!#8%$xQ1VQ!%CO:!'UI5S;!#X4%S;zO!%M}/!xO1O!xOFJ!xO;L!xO+L!xO+L!xO+L!xO%{!xO&|!xOC!+cv%S;}!u?1~!xO0MQ;|!xO:!+fQ%4!+f-$S<0!xO5|!xO/|!sv&!xO3!v?0P!v?FK!v?;!+cb'!s0$!v?%M!v?+M!v?$<1!v?%<2Q;df1!v?51K!#9I$!vE&!&Cs%S<!x^1<4!vE0NQ<2!vE:!&FN%4!&F'$S<!%KR+1!vE&<2!vE-<2!sS%!vE2!{fA!'[y%4!'[V$S<6!{f4!'[p&S<7!{f@M!{f$<8!{f?!'[E5S<9!{f&<:!{f0!xG+R!xGFM!xG;!&D0'!s0$!xG%O!xG+O!xG%;!xG&<Q;df3!xG86!xG-!+eJ%S<=!u?1>!xG0Q!u5&S!u5FN!u5;P!u5+P!u5+P!u5+P!u5%?!u5&@!y^:!+i<%4!+hq$S<A!xR+4!y^'@!y^/@!sS%!y^3!v357!v3-!&Eh%S<B!v31C!v30R!v3&T!v3FO!v3;!+g_'!s0$!v3%Q!v3+Q!v3%D!v3&E!v3:!&IZ%4!&I7$S<F!v3+5!v3'E!v3/!sS&!v30!|iA!'bx%4!'bU$S<G!|i4!'bo&S<H!|i@Q!|i%I!|i?Xf1O2S<J!|l3!+,>%S<L!|l0!x829!x8$<JO3S<M!sg1N!x/0U!x/&W!x/FR!x/;T!x/+T!x/+T!x/+T!x/%O!x/&P!x/:!+k5%4!+jj$S<Q!v}+8!x/'P!x//P!sS%!x/1!uQ/V!uQ&X!uQFS!uQ;!+i='!s0$!uQ%U!uQ+!%RN$<R!uQ&S!uQ:!&Jv%4!&JS$S<T!uQ+9!uQ'S!uQ/S!sS%!uQ-!zXA!'gf%4!'gC$S<U!zX4!'g]&S<V!zX@U!zX%W!zX?!'g25S<X!zU'Y!#8C0!wS'X!wS&Z!wSFU!wS;!&Iw'!s0$!wS%W!wS+W!wS%Z!wS&[!wS:!+lW%4!+l4$S<\!vK+<!$P|/[!txFV!tx;X!tx+X!tx+X!tx+X!tx%]!tx&^!xj/^!tj%!xj0!u93!&L@%4!&Ku$S<_!u9+=Q1R!#g@$<`!sH,O3S<af!$nJ$3S<b!sx&!s^3!uq+\!uqFW!uq;Y!uq+Y!uq+Y!uq+Y!uq%c!uq&dQ;E!uq+d!u$&RQ;G!zF%e!uy<]!uy&[!uy&f!uA+>Q!uq%[!uq+g!zi%!$^%$<aQ;\Q!#Sj&5VQ<!%>:&5U!#Sb15V!#Sb'<`!#Sb0<h!#6j&L!sP$UQ!-\4%<!sm$dO3Q<`O3S<!%SI$=Q<`!|R$!u=3!+m}%4!+mZ$S<j!u=+@f0!s?,O!%Sw$HS<kf1Q5Vf0O6S<l!sv5!'pd%4!'pA$S<m!sv+?!~h&!'p[&S<ng03RMS<o!#3`=`!sv&!,~z$S<p!#3`3!-#<&S<q!#3`?[!x@%r!#3`>!,~r5S<s!#3`&t!#3`&f@Q9P!{&'!vP-!t`&!vQ'S<u!t`&@!t`/1Kf@!$^a$<v!tj&Z!tj%w!sK3JO2S<x!$^^$<y!u&01KfB!#Ad,!+qC5S<zO2S<{O2S<|O2S<}f0Q9P!t^'<|g03Rg!xs$f@Q2!#8B$f8Q4DO6S<~Q9PQ<wQ<{!yW&!t6%_!u0$!s6$JQ1=f0!v|/!y:%p+04UQ<vf8Q2H!%pi$Q2MQ2HQ2S!vi%O6S=!tY$<yQ<z!t-3JO2S=1!t1/5Z!t&'fMQ<xf8Q2J!t#-J!t#+S=2O6!vE%f:f1g03VDf1Q2SQ2SQ4Df0O5O2i2]2Hr!sv$]!s+$1S=3!$0<%=!s,$i2^3Hms!|y$^!}#%i2_4__rc!s4$_!s]$^i2`4Hinv!s4$`!&QF$n2111000010!$m0$!wU$0!sh$a3Hf!tF%a!sSEb2H!-We$b!sRC!zR&!sL&0!sL-123!sL$212Ii2c4Hsok!s4$ci2d3Hfb!s3$di2e3Hv!s3%ei2f5Hpin!ut%fi2g4Hsc!$u4$gi2h4Hsc!sy%h!tG$!$rk&5aQ2TO3!%]X,!%m4&!$jL+FQ2TQ6GQ!%ks/=5!#e\'3S=6O3S=7Q!%a[1=6Q!%^[-!sY,Q6jQ!%]{16oQ!%\`&Q6w!tc%2nQ6}!&FI%!%ZK%!s+$!%ZD%6~Q72!%=lA7<!sq+7A!sq0!%='P7O!sn,R!sn'!%2,@7Z!#bN$=8!s\$^O1S=9!s_,!%PZ,!sM%:Q7^!$x%%4CQ!%;\+Q3yQ8L!%;W1=;i2i2e!#50$iS=<Q1PQ2Tf1!$xN+Lf0O2S==i2j2H!$'o$jS=>!sX$NQ=9e!xw07e!tU&?Q!tt'!sG%!%Ml'!to5=;!sH%S=@!tM1==!t='A!t=;j!t=&B!t=2!%Nf6!$yZW!w=&oO1S=C!w=/=:Q7oQ!v#,C!th'=?Q!sP'!uq6oQ!uC,!sY,B!sY2!u5V!$yZX!%<T%!%:iE7t!zy,w!zyJz!wd&D!s\$~O1S=E!vb3~!v/-E!xL18!#k1%=FQ!s^'e!u+/!vp%~!yc7LS=G!yc;H!t=;6!t=&I!t=2!%A|k!v#%8:O1S=J!v#28:!v#-J!y0+FQ=J!uq;8:Q!uC,!sY,I!sY2!%AN~!%AN/!%NMk8;Q!%N&F8>!zQ+8@!#7<]8B!sn,D!{AI8F!yB&K!s\$JO1S=L!x@/!sM%2T!sM&MQ8J!+N\%8IQ1CQ1C!#7<$8L!#7?,40003!#x%%!s'$S=!%0C$FS=OQ1P!+%-$!{50!xm'L!{22R!tG&PQ!tf'!yV3!ta4!t:&LS=Q!t:QV!t:&R!t:2!|Fm!w+%ZO1S=S!|F0MQ8Z!u;'YQ!vCCS!|2+PQ!so'!v56!sx/Q!sxKR!sx2!%KT~!%KTY8]!{N,_!{NJ!#C_$S=T!s\$eO1S=U!#4h2e!vN'd!vNDU!yQ19!#B6$S=VQ!s}'e!uK/!wV%!t--!ze,I!t7Q?!t7&W!t72!%9Ck!v@%9BO1S=X!v@29B!#7O,X!yI+VQ!sP'!uk6hQ8iQ8jQ8kQ8lQ8nQ8pQ8qQ8tQ8uQ8vQ8wQ8xQ8yQ8zQ8{Q8|Q!%HT&p!%HW;!%GdD!%Ed991O6!%G@_90Q4:!%Ex+!srC!%F=D!%EL-!%F_s!%I7'96!tz/!%F\86O!%FY'!%F[N!s+$Pi2k4__p!#R?$k!x-397!%F@'Q1Wf!%o@$Q98Q9:Q1VQ99f7O2f9!#UN'!s+;!%FF7!s+$kf0Q=X!$st%_Q1_O2!%FY=p+04XO!$Nf$!s+%Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$!%EX&=W!{b2Z!#6,~!#6,-!%AL~!%ALE!#7#&9!#?O'!#aO$2nQ9EO1!%@42=5O4eQ!%?|&Q!%?w9=7O3S=YO4S=ZeQ=ZQ!%?r$!%?b'=5Q9MO3S=[!%?D5=[O4S=\eQ=\Q!%3/$!$hL$!$[7$;=Q;<Q!$QW+Q!$QR-2T!$QR,=]Q!$Pm3!$PF$!$Oq5Q!$Ol%WO1S=^Q;F!#eN&Q;HQ;JQ;KQ!$?j,;PO9S=_Q=[Q4BQ!$=r3!s@$O4S=`O2S=aQ1JQ;SQ!$=m1!tm%!$=L/=`!$=L$Q!$9b<Q;`Q;bQ;cQ=_O1S=b!$8A7Q;eQ;fQ=bO!$8,'=cQ!$7n1=d!#r~/JQ;bQ=_!#m:'!$7O7Q;l!tG&e!$-='!$5z$Q;o!s@&fO!$7@H;rQ!u50=cQ!$5j1=gQ!$5j3!tp/!$5P7!th-!$5P%!t`:!#sK5!$560Xp!$56-=hQ!$41:;|!u@5!$2[0=iQ!$2[3!u@-!$2A8!u@-!$2A%!u@4!tO&<2Q=b!$1&,=cQ!$0e1=jQ!$0e3!tO/!$0K7!tO,!$0K&!tO2!va6!$010!va$!$01'=kQ!$/+4<<Q=b!$,m,=cQ!$,P1=l!u20QQ<@!u20!$'w7!u2-!$'w%!u23!t=,!$'Z0=m!t=0RQ<E!t=0!$&%7!t=-!$&%%!t=0!vG7G!vG4!$%g'=nQ!$$_4=cQ!$$K1=o!tx0UQ<P!tx0!#~r7!tx-!#~r%!tx1!#~r0<S!sx0!#}A7!sx-!#}A%!sx-!up7U!up4!#}#'=pQ!#{z<<[!t[0!#zI4<^!t[/!#y2%!t[0!s`%!#xp2WO1S=qp!#xp-=r!#xp'=s!s^:6_Q<dQ=^!t@$!#wD2!#w&/!t'%!#w&'=t!#w&-=r!#w&/XQ=q!#w&&W!#w&2X!#w&'=q!#w&0=u!sP$!#w&'W!#w&,W!#w&$=qO3S=v!#oI%=qQ!#v>$Xf0O6S=w!u/'!#u|/!we$!#u|'=xQ!#uw4!#u]0!sW$!-us'!#tUF!sX$!,fu'<}f0Q!#o`$!uP$!#oY%!s+$!#oQ%!s+$`!#nHGa!sLH!#o<i!s+$!#qK$d!s+$e!s+$!+[w$g!s+$!#ne%!#im%1!$l,$f0!&OP%A!#C&&012@!x=&!&fq%!+nC$!&fi&2TO2Q1DQ!&f_32T!&f_:2TO2S=yf!&f_2!&ee2!&eP1!tJ+S=zQ!&e+4!#Pg'!t;/?!t;&{!%_Z$!#p8%!#Dv,ep!$}^$!$&5C!&de'UQ5gO3S=|!$&C/m!$%n$=}O3S=~!%^I$Q!&WZ$!&RJC!&W@P!tG1!&Vk&>0!$rd$>1!&Vk-!&S?8>0!&VW'!v[$!&S?2=}!&VQ%>2!vP&=~!&VQ&!&TlG>1!&TlD>0!&Tl@=}!&Tl%>3!tS-M!#u7JrQ!&R>$!&8s%>4!%eK2|!#P@$1UO3S>5!yS%!s+$!#uXS6rQ!&N&$!t:'6!t:27@!t:/7!t:-!&3~S!&JJ$!t7'8!t73Q!t7/!#ua,!&%I?!&Hq$!sz':!%mw$>;!s}-]!s}/<!s},!&>30!&GT$!sn'=!sn&>Q!sX'!#R+$!&D2-!sa,i!sa/!%oJ%>@!sa2!&DPU!#]#8!uS0n!uS/A!uS2>>Q!s:'!u55>@!sC2!&FAn!sO$!#tJd6rQ!&ET$!v{'!&:?27v!uv/C!yJKy!sz/D!ww&E!s}-}!s}/F!yJ;8!&Ey->G!sn&HQ!sX'!#hQ1!sa05!sa/I!sa&J!sa2!&Csk!uS/89!uS/K!yJ3HQ!s:'!u55>J!sC2!&CX~!&CXx!#t1I6rQ!&C&$!wi'L!z828?!vd/M!v3%!s+$!#5mS!&Bb$!t7'N!t73C!t7/O!{IJ!&BB$!sz'P!yv&Q!s}-H!s}/R!{I<Q!sn/S!sn&TQ!sX'!{I?U!sa/U!sa&V!sa2!{Im!uS/X!uS/W!{I3TQ!s:'!{I6V!sC2!{I~!{I1!&>|O!&>q$!v{'X!yJ3^!uv/Y!yJK`!sz/!&^+%>!&YG,8c!s}/\!yJ;9!#?6/!&@]$S>^Q!sX'!#o{1!sa0>!sa/_!sa&`!sa2Z!yJl!uS-9A!uS/a!yJ3^Q!s:'!u55>`!sC2!&+9~!&+9~!&+9O=y!z429!#4X/!'2A%!&'P1=}!&'P'=}!&'P/>c!#Gh3MO4eQ!&'K$=~O2S>d!#jM4=}Q9IO4S>eeQ>eQ!&'33>0O3S>fQ!&&_4>0!$~x$>geQ>gQ9PQ!&&9$!&%v$!&%[$!&%@$!&$}$!&$b$!&$@-!%zF$!#O=%>h!%Op$>iO2S>jO2S>kO2S>lO2S>mO2S>n!&$8,>n!&$8'>m!&$8'>l!&$8'>k!&$8'>j!&$8'>ip!&$8&!t>$!&$8v!#Na0!&#c&>oQ!&#[=>o!&#[>>oQ!&#I%>p!sG0W!sG-!&#A<>oQ!&#97!ss2]!tZ-!&#9<>o!&#9?>qeQ>qeQ9oQ>o!vR%9rO3S>reS>sQ>r!wO${!xx$~Q1VQ!%w~%2Q:5O2S>tO2S>uO2Q!%tU'>uQ!%lE'>tQ!%gk%2!%gk&0Q71g03kd!wO$Wg03lR!s1+mGO3Q1UO4Q:DO4Q!%b:8Q!%b5Q!xN1!%a`&>v!%a`$>wO2Q1XQ>w!%a79>v!%a`$>x!sO&x!sO>>O2S>y!sO&y!%a`9>v!%a`$>z!sO&z!%a79>v!%a`$>{!sO&{!sO>CO2S>|!sO&|!%a`9>}eQ>}eQ:RQ>vQ:[O2S>~eS?0Q>~Q!%Xs3Q!%XnQ!w02!%XA%?!%_m%3S?!u1$XQ?2!%XAB?!%_=-3S?3!s_&3!%WeB?!%^b%3S?4!sZ&4!sZG!%XA$?5!sZ&5!%XA;?6eQ?6eQ!%X<Q!v92!%Wg%:yO2S?7eS?8Q?7!|C$!%VN+?1Q;1O4S?9Q3yQ!%Oq4?1!#\3$?:!%Oq0?:!%Oq/Q;5!sq$!%Ol,;6Q!%OY,?1Q!%OK&!s1%!%OK3?9!%OK$Q!%OF,?1Q;;O4S?;eS?<Q?;!#|J4;@Q!%M~Q!vD'S?=!#|^;QQ9NQ!%:W&Q!%:R6Q!%:M4?=!%:M&?>!%:M5!#|#A!xW%!%6^H!xW1!%61&??!%++,;!#w{0JQ??!$jC-!#|/5??!$hj,??!s\%!%49w!u52!%3d%?@!u5/!%382?!${h/!#|L5?!${N-?@p!%2vK!%2:2!%1}$=zQ!%1T'?AO!#|I7!uj%!%1TH!uj2!%1#%?B!uj/!%0S2?B!uj/!#|v5?B!uj/Bp!%09k!t|1!%/d&?C!%/d,!%/23?C!t|0!#}K4?C!t|/!t8$!%-p@!%-42!%,w$=zQ!%,N'?D!#w50!%,NP!u\2!%+y%?E!%+y,!%+G_!t-2!%'r%?F!vF0!#~_4?F!vF/Fp!%'X:!%&~_!tj2!%&Q%?G!tj0!$#44?G!tj/Gp!%&7A!%%S2!%%>$=zQ!%$j'?H!x00!%$A_!uJ2!%#l%?I!uJ0!$#^4?I!uJ/Ip!%#Ro!tb2!$~}%?J!tb0!$$H4?J!tb/Jp!$~c?!$~#2!$}j$=zQ!$}A'?KO!$$E9!uB%!$}AH!uB2!$|l%?L!uB0!$|R`!t12!${}%?M!v+/Mp!${}3!${-j!tM2!$zY%?N!$zY,?Np!$zY1?O!tU+!$yu2<hQ<iQ<lQ<n!$$&/!$v?2!$v&$=zQ!$uY&O!$$#/!$u42!$tm-<xQ!#S6+?PQ<zO2S?QO2S?R!x[$!$t6+?RQ!$ss'?QQ!$rw$!sY$!$&T&!$rj/!s}+!tY$!$ro$Q=2O6Q!$q{&!$%>~!$%>~!$%>H!#Z1&{Q2!$p}+!#}`$=7Q!#{P1=6Q!#z5-!$pFK>4Q!$E|&>5!$pF`>6!sq,7!$`0]>8!sn,9!$W`H>:!sY$S?S!s\$<O1S?T!#`|-=:Q><!$l/+?Te!w&0>=!sf&UQ!s^'!#v[1!sg&A!sg;!$Vq%?V!sg2!$nZk!uQ&AO1S?W!uQ3A!uQ-W!th'?UQ?W!uC<A!uC-!sY,V!sY2!$nZ~!$nZY>!$f?+>C!y5JD!wd&X!s\$FO1S?Y!vb3F!v/-Y!xL2G!sf&ZQ!s^'!#m{1!sg&H!sg;I!sg&[!sg2!$ddk!uQ&KO1S?\!uQ3K!uQ-\!xZ+ZQ?\!uC<K!uC-!sY,[!sY2!$n+~!$n+~!$n+C>L!y{,M!#4z^N!sn,O!zkJP!yB&]!s\$RO1S?^!x@3R!x@-^!z&2S!sf&_Q!s^'!xN6R!xN-!sg3U!sg&`!sg2!zkm!uQ%WO1S?a!uQ3W!uQ-a!z8+_Q?a!uC<W!uC-!sY,`!sY2!$kk~!$kkY>X!y5,Y!y5J!%+Q%?b!s\$\O1S?c!vb3\!v/-c!xL2!$m-$S?dQ!s^'e!u+/!vp%\!$|V6IS?e!$|V9?f!t=;_!t=&g!t=2!$kRk!v#&aO1S?h!v#3a!v#-h!y0+dQ!sP'!uq6aQ!uC,!sY,g!sY2!$cI~!$cI~!$cIO=y!z],b!$cI3>c!$cI1=}!$cI%!#wz9=YO4S?ieQ?i!#wz%>fQ!$c,4>0!$`p$?jeQ?jQ!#qX$!#l+$!#gi$!#ea9!$br6!#e:<!$b@$!$aw@!#dv/!$awI??!$]F,!$a=3??!$a=A??!$Sl,!#d4&!$a,K?@!tK/!$`p2?@!$`pA?!$Zy-!#cJ&!$`pF=hQ!#c':?B!ta/!$`92?B!$`9A?B!ta/!#bA%!$`9:?C!$`9,!$_|3?C!$_|A?C!t:/!#_'&!$_|==kQ!#a84?E!$_Z,!$_E3?F!$_EA?F!tS/!#_d%!$_E5!$_03?G!$_0A?G!t$/!#^z%!$_0<=nQ!#^[1!$^Q3?I!$^QA?I!tA/!#]q%!$^Q>?J!$^QA?J!sx/!#]/%!$^Q:=pQ!#\h<?L!$^/A?M!t9/!#[<%!t9/!$]R>?N!$]R&!#Z=+!$]03=uQ=vQ=wQ=x!#TU5!'\K'a!'\K%6nO5Q6q!#h5+e!#\CE`!s:'U!s/&!+:v'!'u~$!1'a<Q!+;<,!s$'!#]/$!%Y7'!/8O'!s0$!%Y7$b!%Y7'bO1O4S?k!#xV$;FfFO3!wH,d!u;&f!u;Fa!u;<6y!tuFc!tu+c!tu+c!tu+c!tu%l!tu%!y&$!#;E$6rQ6rf5!'uG+b!$4z$!+#U$!$:3+!#;k%!$eb3!y&&p+04i!#9q%!0HZ3!$`/$!0HWC!vO$!$-|&=z!%W:8!0H/E!#=Y$!s+$!&`c$!$78$!#[2/!z641UO5Q72!z6lU!wy,S?mO3O3S?n!x#/!yIi!sz2!xN/!#Oc4!uk+i!'p4%76O5S?oQ79!un,m!tFFh!un3!|u+!'@D9S?pQ!u|%!zz8j!zz+j!zz+j!zz+j!zz%q!vN+N!vN/l!u-&n!u-Fi!u-37=!te?k!te+k!te+k!te+k!te%r!|a9Q!+#'-j!|b&tf5O1O2S?s!|iQ5!+eO%4o!|i9!+eCF4l!|iB5!+djES?t!|l:!#V1/!z#4!&x+&5S?uQ7E!z+c!y|&!|f'v!{j0!y>h!sz2!xS/!+,m'jO2S?w!+,3/jO!+,h&!xa'{!s@,O3S?x!s8,kO2S?y!#S7%!sh+lO2S?z!sk&l!sk$S?{!yp<!$^E$S?|Q!'P<+?}!ytR!+f|%53!yt853!ytF50!ytC!+f?ES?!'z9+!v/+mO2S@0!+//%!ue&@1Q!+-Y-!s<$3Q?|O2S@2!v8&o!sQ&!#?S&!sT'5!'Xr%@4Q?S!v6A!+eM%57!v69!+eAF54!v6C!+dhES@5!v6,!u='1!u=&6Q=:!#Wo+!%]G'!'Vo+!uY@!/47%58!uY9!/4'F55!uY1!zi'g03mlS@7Q15f0Q2OO3Q6rQ!s6+QO3Q2T!#K5$TO3!v53!/4-GO2S@!'\K$!'YA&?UQ!vK'!#Wj$!+1W'@6O1S@9!vL1@!vL1!ss1S@:Q?V!sv2!#Vf@!#V],S@!#\?$!#Zt$!~-%m!zR&<Q!sC/!#Y&-1!#Y&?`!s+$b!s+$!#mo7!#6w4UO5S@=!#@h/!#6rXU!#6m&@>!#6mt!sz2!#6m-?wQ?xQ!#6#'?zQ!#5e7!#5X$!$Y7%@?!#5X4!#3b,@0Q@1Q@2Q!~{+@4Q?XQ!|u-@6Q@:Q?Z!xl2!w/%!y\3G!y\A@Q?[!sn2M!y\MA!y\-@<Q!s6/!yOe!#^tB4HfXf3f2!$#i%!#_c-!sy/!#nA7!#H14!#>C&!#>@/!#H6a!#>I%!#H;+@B!zd%CO!#H;s!sz2!#H;@!#G}f?pQ!uE%!}$u!t827=!t87!#FZ:2TQ!#FA6!#DKH!#D0n!x['D!v?u!sz2!#4AO2TQ!#Bc6!#41C]!#415_!#41:@@Q?`!#3^\E!#3^1E!#3^n!#r|'!#9qi!xV'F!xVvF!xV`!#9aWb!xV3@Q?d!x92I!#9a6!#tJ'!#9a7Q?g!sk2Z!x~MG!x~2G!x~oM!#9^t!#:YCEfQf>f6!sy1!x,&!%8u$ZQ2T!#]pGa!#T,%_!#T,8_!#T,F\!#]pBc!#]pJefJ!%=E%!%@%~!%@%~!%@%c!sJ1p+046O1!x2A!/Nk%4!/Nk84=p+04!/Nk$4!/NkF4!/Nk?4!/NkU4!/NkE!vS%D!s+$=i2l3P26!sB$li2m3P25!s3$m!wyB=i2n3P24!s3$n!sSEo3P2!$E7$o!sSEp2P!t}%p!y%7!sR1q2P!%g%$q!sR?!ub%r2U!%df$ri2s3UP!%dy$si2t3UH!v0%ti2u2UO!s2$ui2v3MZm!s3$vi2w1!%e^$wi2x3MH!s>%x!s9'y3MP!s9%y!s9'z3MW!s9%z!s9'{3_H!%hu${i2|3HG!&9I$|i2}3_H!u@%}!ulE~3_H!%iv$~!sSD303_H!xQ$30!sSE13_H!xq$31!sSC!sF+0!ss;23_H!y9$32!sSE33_H!y9$33!sSE43_H!y:$34!sSE53_!+]a$35!uwE63_H!s3$36!sSE72_H!sR$7!z<D383HflpB2138i394RODP!s4$9i3:4RODS!s4$:!s:%!s2%i3;3HIN!t0$;i3<4HOUT!s4$<!ulE=5Hstrm!sU$=!uAE>3HPB!sS$>!sSE?3HHD!sS$?!sSE@3HPV!sS$@!sSEA2HW!sR$A!sREB2HS!sR$B!sREC3Hsp!sS$C!sS=i3D2RF!wB$Di3E2Ch!s2$Ei3F2Cp!s2$Fi3G2Cw!s2$Gi3H3Hol!s}$Hi3I3Hao!s3$I!weEJ4Eout!sT$J!sTEK3Ein!sS$K!ubEL2Lh!sR$L!sREM2L!v5%M!sREN2Lw!sR$N!{TEO4HGOT!vE$Oi3P3HR!s3%Pi3Q2HC!sm$Q!s+$3i3R2MF!s2$R!tSC!sL$4!sLH!~JFS3HR!tY%S!sSC!wiC!sl$6!sLH7!x]ET2Zs!sR$T!sxHE!v/HF!sLHG!xJC!v{%i3U2MP!s2$U!w/EV2M!}`%V!tRH!#6xEW3Hpb!sS$W!syH7!syEX3Har!sS$X!sSEY3Hsc!sS$Y!sS'1!{s<Z4El!,0T$3Zi3[3Eh!s3%[!xxE\3Ew!sS%\!sS=i3]3HS!#<'$]i3^3HRZ!s3$^!t/E_2H!#8E$_!u>+0!u>9!sX$Ei3`3F4!se$3!#JCB!#N'%!sLCi3a3F!#Dz$3a!wAEb3F1!#@^$b!sSEc2F8!sR$c!tT=i3d1!#8D$di3e2H!#7w$!#R]$@i3f2P9!s8$fi3g3HRG!s3$gi3h3HFR!s3$hi3i3HDI!s3$i!s_$0i3j3le!#7[$ji3k2l!s2%ki3l1X!s1$li3m1!#=8$mi3n2m!#@4$ni3o4reg!xf%oo").
Qed.

(* ------------------------------------------------------------------ *)
(* +0x1b0: last = (flush == Z_FINISH) (SP+48) & all in s2, _tr_stored_block(s, 0, 0, last), ra = +0x1cc *)
(* ------------------------------------------------------------------ *)

Definition b2_last (all : bool) : Z := if (flush =? 4) && all then 1 else 0.

Lemma land_f4_all : forall all : bool, Z.land F4 (if all then 1 else 0) = b2_last all.
Proof using . intros all. unfold b2_last. destruct all, (flush =? 4); reflexivity. Qed.

Lemma b2e_1b0 : forall regs m1 m X ln len (all : bool),
  DI m1 m X -> FRM ln m1 -> HREGS regs -> getr regs 9 = zw len -> getr regs 11 = zw (if all then 1 else 0) ->
  0 <= len < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x1b0)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f__tr_stored_block) : word) m s6p_rom)
    /\ HREGS R /\ getr R 9 = zw len /\ getr R 18 = zw (b2_last all)
    /\ getr R 10 = zw S /\ getr R 11 = zw 0 /\ getr R 12 = zw 0 /\ getr R 13 = zw (b2_last all)
    /\ getr R 1 = ((waddr! (AddrP.f_deflate_stored + 0x1cc)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 18]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X ln len all HDI HFR HRG P9 P11 Hl. open_frm HDI HFR. open_di HDI. open_hregs HRG.
  run 10%nat (@nil bool) [RVal (EVar 36)] [(9, EVar 34%nat); (11, EVar 35%nat)] [(34%nat, 2 ^ 31); (35%nat, 2); (36%nat, 2)]
    [len; if all then 1 else 0; F4] X.
  all: try solve [destruct all; lia].
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|].
  repeat (split; [first [ reg1 HR Hfr
                        | let A := fresh "A" in symex_reg HR (18%bv : reg) as A; rewrite A, land_f4_all; reflexivity
                        | let A := fresh "A" in symex_reg HR (13%bv : reg) as A; rewrite A, land_f4_all; reflexivity ]|]).
  fr_weak Hfr.
Qed.

End Walk.
End FXG.
