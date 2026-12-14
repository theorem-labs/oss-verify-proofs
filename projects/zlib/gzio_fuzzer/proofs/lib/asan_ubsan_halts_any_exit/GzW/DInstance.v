(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Image Cells Step Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzW Require Import DInitKit DInit2c.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_DInstance () := KReplay.lz_vm "##lUI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit3GzW9DInstance6dstate00C:!t#q8!s/'3zrd!ul25Logic3and!ue/!sA-2ex!s@4!vI,4list00C!v%eLib4Step8rw_cells!szi5Image5psegsC56Stdlib6ZArith6BinInt1Z3add!z4>Z!ygI1!u$e1P6Z_drep=zs_priv!v%&!y#{7dlay_of!us@!uNgZ<DeflateState6cs_msg!s~t7ds_strmC!}Pr4dd_x!t|t<cs_data_type!t+t8cs_adler!zTn3DST!sue2Gz;GzContracts5keepsK!#3h@2!#40<prod!#9'-!sF81!u,h5GzRel;ZSTREAM_PUB!s}n<!s}'SIZE!s~n5fp_of!#3I}blocks!y}n6st_lay!zwodsBI!sum!#65%k!#;?f!s{%kit;!s{$range!#:H<2lt!v5n5dl_A!#;]=pow!t<s!swtp!swsh!swsb!swn4dl_SK!#CI;1K!#CI:!#@'g7Z_dview>!#C&&_agree!t%o<!sx$_on_sub!#4c{;keep!u4l!#>k4s!s{ww!s{wp!s{wh!s{wb!#>aA!{b:or01!#LG9q00C4!#5R%5Lists4List2In!|U:q01!#6';>pow_pos_nonneg!#7h=e!t]84True00!s^<:pow!t&&!#AB;:comparison!sp>7!sL%eI!ur'9micromega:ZM!s1';!s\%!x'$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'!wy,!su35eKind!#DW<uni!t\?4ki!#6@$!t|D5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp22K!v>A!uvG3!sj<!#Y0&2!t~I3!t~E3!x]<8B!t^&!sH6!{--CZ!sT$Checker_sou!y:?bool!#Jk>!sF$1!t@A=!t@0!sR6!|&&4find!uxE7!#<Mn8!#<M&!~|<6of_na!#E<e3Lib5Cells:!#>j$sizeI!s}n4cell00K!syt1C!#c'?7Z_to_bv!#C]m7msg_pt!#TZn9Z_ZCALLOC!s{n8Z_ZCFREE!w;u2!syu5!}~<3nat!#5a=!sE$!#`]n9DST!#ED%!#N';mul!#@P;2I!s@;!#f385False!#;37!#3d15!u\oag_!#Uc$".
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Record dstate (ptr : Type) : Type := mkDState {
  dd_x : deflate_state;
  dd_s : ptr; dd_w : ptr; dd_p : ptr; dd_h : ptr; dd_b : ptr
}.
Arguments mkDState {ptr} _ _ _ _ _ _.
Arguments dd_x {ptr} _.
Arguments dd_s {ptr} _.
Arguments dd_w {ptr} _.
Arguments dd_p {ptr} _.
Arguments dd_h {ptr} _.
Arguments dd_b {ptr} _.

Definition set_dx {ptr} (d : dstate ptr) (x : deflate_state) : dstate ptr :=
  mkDState x (dd_s d) (dd_w d) (dd_p d) (dd_h d) (dd_b d).

Definition dcall (c : cstrm) (inb : list Z) (ao : Z) : ZCall :=
  mkZCall (map (fun v => v mod 256) inb) ao (zstrm_of_cs c).
Definition call_strm (c : cstrm) (inb : list Z) (ao : Z) : cstrm := cstrm_of_call (dcall c inb ao).

(** The stream before deflateInit2 (its per-call fields are reset by every [call_strm]). *)
Definition cs0 : cstrm := mkCS (arr_make 0 0) 0 0 [] 0 0 0 0 0 0.

Section Instance.
Context {St ptr : Type}.
Variable addr : ptr -> Z.
Variable mal : Z -> @M St (option ptr).
Variable fre : option ptr -> @M St unit.
Variable fresh : ptr -> Z -> @M St (list Z).
Variable dinv : deflate_state -> Prop.

(* sizeof(deflate_state) is 5968 (bi_used and slid with their pads). *)
Definition dblocks (d : dstate ptr) : list (ptr * Z) :=
  [(dd_s d, 5968); (dd_w d, 65536); (dd_p d, 65536); (dd_h d, 65536); (dd_b d, 65536)].

Definition d_tin (d : dstate ptr) : Z := cs_total_in (ds_strm (dd_x d)).
Definition d_tout (d : dstate ptr) : Z := cs_total_out (ds_strm (dd_x d)).

(** The kit's layout for a stream at [S] holding [d], with a call's input / output pointers. *)
Definition dlay_of (S NI NO : Z) (d : dstate ptr) : dlay :=
  mkDL S (addr (dd_s d)) (addr (dd_w d)) (addr (dd_p d)) (addr (dd_h d)) (addr (dd_b d)) NI NO.

Definition zrd (m : mem) (S : Z) (d : dstate ptr) : Prop :=
  let L := dlay_of S 0 0 d in
  let c := ds_strm (dd_x d) in
  (exists p3 resv, rw_cells psegs m (S + 48) (zs_priv_cells L (cs_msg c) (cs_data_type c) (cs_adler c) p3 resv))
  /\ DST m L (dd_x d) /\ dinv (dd_x d).

Definition gd_deflate_of (d : dstate ptr) (inb : list Z) (ao flush : Z) : dstate ptr * Z * list Z * Z :=
  let x0 := DeflateState.set_strm (dd_x d) (call_strm (ds_strm (dd_x d)) inb ao) in
  let '(x1, rc) := deflate_core x0 flush in
  (set_dx d x1, cs_next_in (ds_strm x1), rev (cs_out_rev (ds_strm x1)), rc).

Definition gd_reset_of (d : dstate ptr) : dstate ptr := set_dx d (fst (deflateReset (dd_x d))).

(** TRY_FREE: only the non-NULL ones are freed. *)
Definition ofree (r : option ptr) : @M St unit :=
  match r with Some p => fre (Some p) | None => mret tt end.
Definition ofresh (r : option ptr) (n : Z) : @M St (list Z) :=
  match r with Some p => fresh p n | None => mret [] end.

Definition gd_end_of (d : dstate ptr) : @M St Z :=
  mbind (fre (Some (dd_b d))) (fun _ =>
  mbind (fre (Some (dd_h d))) (fun _ =>
  mbind (fre (Some (dd_p d))) (fun _ =>
  mbind (fre (Some (dd_w d))) (fun _ =>
  mbind (fre (Some (dd_s d))) (fun _ =>
  mret (if ds_status (dd_x d) =? BUSY_STATE then Z_DATA_ERROR else Z_OK)))))).

(** deflateInit2_ zeroes the state block past its first 8 bytes
    (memset(s + 8, 0, 5960)) right after the allocation, before it sets any field; the first 8 are the strm
    pointer's slot, which it then sets. *)
Definition zero_past8 (j : list Z) : list Z := firstn 8 j ++ repeat 0 5960.

(** deflateInit2(strm, level, Z_DEFLATED, 31, 8, strategy): Z_STREAM_ERROR for a bad level or strategy;
    Z_MEM_ERROR when an allocation fails (the others freed, as deflateEnd frees them); otherwise the state
    deflateReset leaves at wrap 2 ([DInit2c.dinitG2_of]: [dFg] over the state block's bytes after the memset and
    the other blocks' fresh bytes). *)
Definition gd_init2_of (level strategy : Z) : @M St (dstate ptr + Z) :=
  let lv := if level =? Z_DEFAULT_COMPRESSION then 6 else level in
  if (lv <? 0) || (9 <? lv) || (strategy <? 0) || (Z_FIXED <? strategy) then mret (inr Z_STREAM_ERROR)
  else
    mbind (mal 5968) (fun r0 =>
    match r0 with
    | None => mret (inr Z_MEM_ERROR)
    | Some p0 =>
        mbind (fresh p0 5968) (fun j0 =>
        mbind (mal 65536) (fun rw => mbind (ofresh rw 65536) (fun jw =>
        mbind (mal 65536) (fun rp => mbind (ofresh rp 65536) (fun jp =>
        mbind (mal 65536) (fun rh => mbind (ofresh rh 65536) (fun jh =>
        mbind (mal 65536) (fun rb => mbind (ofresh rb 65536) (fun jb =>
        match rw, rp, rh, rb with
        | Some pw, Some pp, Some ph, Some pb =>
            mret (inl (mkDState (dinitG2_of (G5 (gz_bytes (zero_past8 j0)) (gz_bytes jw) (gz_bytes jp) (gz_bytes jh) (gz_bytes jb))
                                            cs0 lv strategy)
                                p0 pw pp ph pb))
        | _, _, _, _ =>
            mbind (ofree rb) (fun _ => mbind (ofree rh) (fun _ => mbind (ofree rp) (fun _ =>
            mbind (ofree rw) (fun _ => mbind (fre (Some p0)) (fun _ => mret (inr Z_MEM_ERROR))))))
        end)))))))))
    end).

(** An interval [keeps] names is one memory agrees on. *)
Lemma keeps_agree : forall W m m' lo hi, keeps psegs W m m' -> In (lo, hi) W -> 0 <= lo -> hi <= 2^64 ->
  agree_on lo hi m m'.
Proof.
  intros W m m' lo hi K I L H a Ha. specialize (K (wa a)). unfold wa in *.
  rewrite (unsigned_lit a) in K by lia. apply K. clear K.
  induction W as [|[l h] W IH]; cbn in *; [contradiction|].
  intros [N O]. destruct I as [E|I]; [inversion E; subst; lia| exact (IH I O)].
Qed.

(** [zrd] reads only the stream's private 64 bytes and the five allocations ([GzContracts.zrd_keep_law]). *)
Lemma zrd_keep : forall m m' S d, zrd m S d ->
  keeps psegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrd m' S d.
Proof.
  ltac2:(KReplay.run1z (kr_t_DInstance ()) [] "#$`op%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14!s/'5O1S16O1S17g002;Q10Q11Q!sG%S18O1pB1!t1$9Q19g002]S1:g003;p,3ptrO1g004TS1;f3f1f0O3g0061S1<g006LS1=g006fS1>Q18O1S1?Q1?Q1=Q17Q!tB$7FS1@g008ZS1Af6g009lS1Bf4g00:IS1C!u>2:gS1DQ!uA'!u>'EO2g00;LS1Fg00<eS1G!sh$>FS1HQ1Hf3O!s5$dS1Ig00@<S1Jg00AUS1K!u?%f3O2O1S1L!uH$BjS1MQ!s3&DHS1N!s3$!uX$6O4i204resvpB0120O2i212p3!s4$1O2Q!us$EbS1Of4Q1Gf2Q!tS%1O4Q!t>+1O2S1PO3p,4dinvQ1PO1!u<$G1S1QQ1Ag00HHS1Rg00HhQ1:Q1:O2S1Sg00IHS1T!s9%Q1Bf3g00IhS1UO2!s5'K?S1VO2!ul$LWS1W!tD%p,4addrg00MhS1Xf2O1O3O3f5f4O4Q1;f5f4f3O3!xd%f0!wp$!wy0Q1@Q1Af8Q1Bf6Q1EO2Q1FQ1Gf6!u[&5O4S1YQ1IQ1J!ud,5O2S1ZO1S1[O1Q1MQ!s-%N!s-$!vu'!vm'!vg-Q1Of7Q1Gf5!t,&4!vb/4O2S1\!vb-\O!s],8Q1YQ1Z!sD-ZO1Q!vy$Q1RQ1SQ!vb/7Q!v]'7Q!vX%Q!vS2Q1Xf6!vN&9f8!vN%9f8f7!vN/Of:Q1Gf8!t}&7!t}/7O2!t\-!s<'8O2!tf>:!tf+:!tf>9!tf&<f;!xa$OIg00P[f=Q1Gf;!tZ&:O4S1]!tG,:O2f2O5g00QjQ1]!{R$S?Q1Gf<!sX&;O4S1^f0!vr&<g00TVS1_Q1Hg00U2S1`Q1^O1S1aO2Q1_Q1BQ1aQ!}k1Q1D!s+1D!s2'!}{0!s$1S1b!{s$VCS1c!sw'!sV$S1d!s6'D!s%-!sB&e!s,%fO1S1gO1S1hO2S1iO2!u9'Q!u4'V`S1j!u4&k!u4,k!u44!s%55!t~7l!s,%mO2Q!t>8X1S1n!t>&o!t>,oQ!sY=YBS1p!sY&q!sY,q!sY>ZSS1r!sY&s!sY,s!sY4!sV&[dS1t!sV&u!sV,u!u|4e!ub/vO2Q1cQ!wP&DQ!w6%wO1S1xO2S1yO2!s$/!tr/Q1`Q1Gf=!yx&<O4S1zO1S1{!tL,{Q1b!uW8Q1jQ!sT%|!sT,|!v,;Q1n!sT&}!sT,}!sT=p!sT&~!sT,~!sT=r!sT%20!sT+20!w+8Q1t!sQ&1!sQ,1Q!vc%!vH0Q1;f?f>f=O3f0!vP3?!vP&>O4O1S22!sr,2!vM@Gf@!s`&?O4S23O1S24!sc,4!v\?!sT%5!sT,5!v\?!sT%6!sT,6!v\?!sT%7!sT,7!v\<!sQ%8!sQ,8!v\9!up4A!up&@O4S29O1S2:!sk,:!up@!sT$;!sT,;!up@!sT$<!sT,<!up@!sT$=!sT,=!up=!sQ$>!sQ,>!up5Q1;fCfBfA!yL2!ux$C!ux&B!yL%?!sp,?!|E@GfD!s`&CO4S2@O1S2A!sc,A!v+@!sT$B!sT,B!v+@!sT$C!sT,C!v+=!sQ$D!sQ,D!v+7!u@4E!u@&DO4S2EO1S2F!si,F!u@@!sT$G!sT,G!u@@!sT$H!sT,H!u@=!sQ$I!sQ,I!u@3Q1;fGfFfE!xD2!uH$G!uH&F!xD%J!sn,J!uE?1GfH!s`&GO4S2KO1S2L!sc,L!uT@!sT$M!sT,M!uT=!sQ$N!sQ,N!uT5!th4I!th&HO4S2OO1S2P!sg,P!th@!sT$Q!sT,Q!th=!sQ$R!sQ,R!th1Q1;fKfJfI!w<2!tp$K!tp&J!w<%S!sl,S!tm?1GfL!s`&KO4S2TO1S2U!sc,U!t|=!sQ$V!sQ,V!t|3!t84M!t8&LO4S2WO1S2X!se,X!t8=!sQ$Y!sQ,Y!t8/Q1;fOfNfM!v42!t@$O!t@&N!v4%Z!sj,Z!t=<1GfP!s]&O!s]%[!s],[!tI/g00]4S2\!#KO;TQ1BfSQ1EO2S2]!#KR%S!t'&RO4!#KO2RO2O1S2^!#KL$!s-%N!s-$!#KL$S2_!#KO;RQ1GfQ!t&&PO4S2`!t#,PO2S2aO3S2b!#IY&2aO1S2cO2!u4<UQ2]Q!t@5!sV>1BfT!#N5-T!t]&S!ua5S!ua%d!ua&d!ua&d!#N/<fL!tB6WQ1BfU!tB/U!tB&T!tB5T!tB%e!tB&e!tB&e!tB5!t53XQ1BfV!t5/V!t5&U!t55U!t5%f!t5&f!t5&fO1f2!t5/!vg<YQ1BfX!yM&g!t?&X!t?&WO4S2h!tB3W!tB%iO1S2j!tE$!s1$k!tH$!s1$l!vv<0!tH,ZQ!t>%2hQ2jQ2kQ2lf4!s]%g00]OS2m!u%9\Q1Bf[!v?/[!t~&Z!v?5Z!t{%n!v?&n!v?&n!xj;f5Q2m!t=0[Q1BfZ!t=/Z!t=&Y!t=5Y!t=%o!t=&o!t=&oO1f6!t=/f1g00]if[fZQ1BfY!wG&p!t0&Y!t0&XO4S2q!t33X!t3%rO1S2s!t6$!s1$t!t9$!s1$uf5f1O6S2vf0g00_DQ2p!t6&vO2S2w!s6%!s+$CQ15O1S2xO2f[fZg00`]S2y!#T122pQ2wO4S2z!s@2!#YA+bBS2{!tr1|!t4$|Q1b!#T`$!s`:cWS2}!s`1~!s`$!#K>$!s`>dlS30!s`031Q1BQ31!s`CfAS32!s`13!s`$3!s`CgVS34!s`15!s`$!#J4$!z~$hkS36Q1SO1S37O3!s$'S38O3!xd$!vn$fNg00iKS39g00ieS3:Q1SQ2zQ2zO3g00j?S3;!s9&38!s9%VS3<!s9%O2!s8$k0S3=Q1dQ1xO2S3>!#9U&dO2S3?g00kXS3!#Lj$x!#9T%HQ1yO2!#cY%3A!s/'BQ!sN&!sa$Cg00l4S3Dg00lPS3E!t2%f1O3pB0000i222Ha!{7$2S3FQ3CQ3D!si'!t-+pB1!sF$GQ!tt&hO2S3HQ3?!sQ'h!td,i!td,I!s/'J!t#'!tO%h!tO,!tI'K!tI1i!tI3Lf1Q3<g00m4g00mZ!uZ'O2Q3?eS3MO1S3NQ3If4Q!s3%OQ3Ap-0Q1:Q36g00n;S3PO1Q1>Q3PO1g00ngQ1:f1O2S3Qg00oES3RQ1:!sB$ocS3Sg010GS3T!s;&112S3Ug011QS3VQ3Vg0121S3Wg012QS3XQ!sQ&Q3UQ!sG$Q!sB$35S3Y!sB;YS3ZQ1:g014DS3[!zg$HO2S3\g014gS3]g015N!s>$3O2S3^O4g0161S3_O7g016Q!t%7f3O6S3`O7S3ag0175S3bQ3VO1Q!tY9Q!tT$Q!tD$7WS3cg018>S3d!s<$^Q!th&EO2O3S3eO4Q3_O7O8g018a!sw,WO2S3fg019Cf0f2!wy$1:5S3gg01:US3hO2Q3:Q!s6$;5f0f!x0$hO3dg01;a!uu%f1O3O4S3ii234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!yk$6i274__p!s4%7!xy&!#CA&f0O2!xi%j!z2'Bf1!uW%!z9/6!s+$7f0!#CY$f`!#CX+f`f?O3i287__arith!tS$8i296__sat7!s6$9i2:!s6%5!s6$:i2;!s6%4!s6$;!s<'<!s<%6!s6$<!sb%Q3>Q3BQ3FQ3GQ3HQ3JQ3KQ3L!}>&2xO2S3k!}>,2!~|-c!sH,l!}I,m!s/'n!}I02x!}I5o!}I0!sk,!}I'pQ3NQ3mQ3OQ3If7!},&q!},/Q!}$/Q3QQ!|o&Q3S!zC9!|Q8Q3`!ztB!zd2v!zd%rQ!|K$<@S3s!sG$!sD%dO2S3tQ11Q1wO!z$$!{2%7Q!|1IrQ3cQ!sx&tQ16O3S3u!{w+Q3fQ3i!zo%!zc%!zZ%!zR%!zJ2f1!ym&0!#=l$3v!#Km&3@!zO&vO2!wB3!zR1HfcO2fcfBO3!z?'=!ya%9!s6$=!ya%!y}%!z1/!z#/i2>!sZ%8!s6$>!s`%O!z?>NQ3I!xi$A!xYC!vk@e!vk$!#3V&!v[A!sW$@!vM&EO2S3wQ3w!v9$126f0f`O1!uy%!uiG!uQ~!uQ%d!uW'!z5$2xO2O3!ud$r!udQQ3w!~7%3v!ub[O9g01<cS3x!#Dd'g01>8S3yg01>XS3zQ1Rg01?oS3{g01ABS3|g01BUS3}Q16g01C;Q2sO1!#r@$RQ3{Q3|Q!sC$Q1`Q2q!sA8g01DN!s>9Ec!sq8H!s<,g01G7!s>&2t!s>0HJg01I]S3~Q!s%'g01J<!#lF&f5O2!t%32u!t?0f1O1!xK${!#sw$!s$21O1!#Gt$O4eQ!vV-Q3yQ3zQ2v!sH0O6O4O4i2?2PR!x,$?!#JC&f0O2i2@1xn201100001012112@000i2A1H!sP$A!#L&%!sV$!sQ7Q2\Q2bQ2cg01J[fSfRQ2`Q2afHQ2\Q3x!#v@&!#I5'PO2O1S40Q1BQ40Q1bO2S41fS!#VH$<!sY/}!sY12!sY$2Q1mO2S43!sY%S4!s\2!#I&'!s\&5!s\$5g01L0!#p]&lO1S46O2S47O2S48!sq'9!sq22!sq1:!sq$:Q!s\%;!s\'!sY04!sY1=!sY$!#hL$S4>!sY'?O2S4@O2S4AO2Q!#M%41BfQ!#O~%!s0$vO2O4S4B!sN340Q41O4S4C!s@42Q43O4S4D!s@4!v0&!#Jp%S4E!sH4!u_'!sH'F!sH4=Q4>O4S4GQ!#KJ-O3S4H!xr$!tg$fFg01LMS4IQ!#KE$4BQ4CO3g01LgS4J!s<'C!s<$S4KQ!s:,D!s:$!s7-E!s73F!s73G!t''MAS4L!#`N$O2S4MO2Q39Q4KQ4MQ!#LP$4CO2O3O3Q!#Lr$4CQ4HO3e!#6zF!#?'\a!#=_I\Q3cQ3^!#=QOS4N!tg'!#Dg%f1!#=36S4O!#Db&!}P4!#Yt$4P!#uB+Q4PfH!#=V+B!#<z$!s6%Bi2C!s6%!#8?$Ci2D!s6%0!s6$D!s<'E!s<%2!s6$E!sb%!w/=kQ3nQ3oQ!#CM0Q!#CF~!#CFKbO2O3S4QQ3]!#BG,1Q1gO1O3S4R!#C9Q4Q!xX$!#C'e!#z;,!#C$'b!#C$C!xp4!#]i$4SO2Q4SfK!xh'!s+$!#=O$B!xD%!xP/!xF/!s+$!#>#%O9Q2\Q44Q4AQ2yQ!~w'2Q43fFQ!~r0D!}~0C!s7$S4T!~m1!s:$U!~p1D!~p3D!~p3!s7$!~k&S4VO2S4WO2Q4IQ4TQ4W!~w$UQ4V!~w'D!~w%!~y,D!~yMQ4NQ!|n6}!|n1!#m9,Q4XfD!w+0!v~B!|F~!|F~m!|F%YQ3]Q!|3-S4Z!|6JY!|6VS4[!|98!#p>+S4\!|<,m!|<<S4]!|?4}!|?1^O2Q4^fG!|?h9Q4@!|?/5Q48!|?2!#=b-48O4S4_!|P3_O3S4`!|P1!s:$a!|P1!s:$b!|S1_!|S3_!|S+S4cO2S4dO2S4e!|V&`Q4e!s/$aQ4d!|_$bQ4c!|_'_!|_'!|a,_!|ac!#Cj'!|a&f!|a/ff@!|a~!|ac!{ZK!|R'g01M^!#9a%!|]%46!#@J&!{zVg!u/&!{a-47!{a>h!{a3!wA+!{a&!w9$ifC!{ah<Q4?!{a/:Q4;!{a<:Q4;O4S4j!{a3jO3S4k!{a1!s:$l!{a1!s:$m!{a1!s:$n!{d1j!{d&S4oO2S4pO2S4qO2S4r!{g&kQ4r!s/$lQ4q!s/$mQ4p!{p$nQ4o!{p'j!{p,!{r,j!{rd2!{r1!$?-,Q4sf<!{r~!{r&Q4gQ!y?62!y?1tO2Q4tf?!y?e!y6,=Q4>!#?22G!x}3GO3S4u!x}1!s:$v!x}1!s:$w!x}1!s:$x!x}1!s:$y!y$&zO2S4{O2S4|O2S4}!y$&uQ4}!s/$vQ4|!s/$wQ4{!s/$xQ4z!y1$yQ4L!y1'G!y1/!y3,G!y3d4!y31!$Ac,Q4~f8!y3~!y3+[Q!#</4!tf+!y3%50O2Q50f;!y3cO4!s$%!#Tv$Q1`Q2`O1S51Q1BQ5!#G;$!#Vi-Q1j!sH&2!sH$!#V[$!sH1n!sH&3!sH$3Q47!sH3p!sH&4!sH$4!sH/3xQ1r!sE&5!sE$5!t1-!#QZ&eg01NA!#Y3%O3eO6fG!#ZW$F2RSpB012Fi2G2Rb!s2$G!#Z,&1010!s#$12!s/&!#ZS$i2H2Rh!s2$H!sR+1!sR;I2Rp!s2$I!sREJ2Rw!s2$J!sREK2Rs!s2$K!sR=i2L1a!x+$Li2M3LAY!s3$Mi2N1K!sc$Ni2O3INV!s3$Oi2P2D!v0%P!#]''!u|:!s+$?!vJEQ1d!s1$Qi2R1!t&%Ri2S2m'!s2$Si2T1m!s1$To").
Qed.

Definition zrdf (b : bool) (m : mem) (S : Z) (d : dstate ptr) : Prop :=
  zrd m S d /\ (b = true -> ds_status (dd_x d) <> FINISH_STATE).

Lemma zrdf_keep : forall b m m' S d, zrdf b m S d ->
  keeps psegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrdf b m' S d.
Proof. intros b m m' S d (ZR & LV) K. split; [exact (zrd_keep m m' S d ZR K)| exact LV]. Qed.

Lemma zrdf_weak : forall m S d, zrdf true m S d -> zrdf false m S d.
Proof. intros m S d (ZR & _). split; [exact ZR| discriminate]. Qed.

Lemma zrdf_zrd : forall b m S d, zrdf b m S d -> zrd m S d.
Proof. intros b m S d (ZR & _). exact ZR. Qed.

End Instance.
